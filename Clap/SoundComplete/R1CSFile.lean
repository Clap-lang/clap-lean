import Clap.SoundComplete.R1CS

/-! The meaning of `.r1cs` and `.wtns` files, as snarkjs's Groth16 setup and prover read them. -/

namespace Clap.SoundComplete

open Serialize

/-- A parser that reads bytes from the front of a list. -/
abbrev Reader := StateT (List UInt8) (Except String)

/-- One byte. -/
def readU8 : Reader UInt8 := do
  match ← get with
  | b :: rest => set rest; return b
  | [] => throw "unexpected end of data"

/-- A little-endian 32-bit number. -/
def readU32 : Reader UInt32 := do
  let b₀ ← readU8
  let b₁ ← readU8
  let b₂ ← readU8
  let b₃ ← readU8
  return .ofNat (b₀.toNat + 2 ^ 8 * b₁.toNat + 2 ^ 16 * b₂.toNat + 2 ^ 24 * b₃.toNat)

/-- A little-endian 64-bit number. -/
def readU64 : Reader UInt64 := do
  let lo ← readU32
  let hi ← readU32
  return .ofNat (lo.toNat + 2 ^ 32 * hi.toNat)

/-- A number in `limbs` little-endian 64-bit words. -/
def readField : ℕ → Reader ℕ
  | 0 => pure 0
  | limbs + 1 => do
    let lo ← readU64
    let hi ← readField limbs
    return lo.toNat + 2 ^ 64 * hi

/-- The next `n` bytes. -/
def readBytes (n : ℕ) : Reader (List UInt8) := do
  let s ← get
  unless n ≤ s.length do throw "unexpected end of data"
  set (s.drop n)
  return s.take n

/-- `n` values of `r` after `acc`. -/
def readArray {α : Type} (r : Reader α) : ℕ → Array α → Reader (Array α)
  | 0, acc => pure acc
  | n + 1, acc => do readArray r n (acc.push (← r))

/-- What `r` reads from all of `bytes`. -/
def parseAll {α : Type} (r : Reader α) (bytes : List UInt8) : Except String α := do
  let (a, rest) ← r.run bytes
  unless rest.isEmpty do throw s!"{rest.length} bytes after the end"
  return a

/-- The magic and the version, then each section as its type and payload in file order. -/
def readFile (magic : String) (version : UInt32) : Reader (Array (UInt32 × List UInt8)) := do
  unless (← readBytes 4) = magic.toUTF8.data.toList do throw s!"not a {magic} file"
  unless (← readU32) = version do throw s!"not version {version}"
  let n ← readU32
  readArray (do
    let type ← readU32
    let size ← readU64
    return (type, ← readBytes size.toNat)) n.toNat #[]

/-- The sections of a file with no type outside `types`. -/
def readSections (magic : String) (version : UInt32) (types : List UInt32) (bytes : List UInt8) :
    Except String (Array (UInt32 × List UInt8)) := do
  let sections ← parseAll (readFile magic version) bytes
  unless sections.all (types.contains ·.1) do throw "unknown section type"
  return sections

/-- The payload of the one section of type `type`. -/
def sectionOf (sections : Array (UInt32 × List UInt8)) (type : UInt32) :
    Except String (List UInt8) :=
  match sections.toList.filter (·.1 == type) with
  | [(_, payload)] => .ok payload
  | [] => .error s!"no section {type}"
  | _ => .error s!"section {type} is repeated"

/-- The field size and the prime, which needs exactly that many bytes. -/
def readPrime : Reader (UInt32 × ℕ) := do
  let n8 ← readU32
  let prime ← readField (n8.toNat / 8)
  unless 2 ≤ prime do throw s!"the prime {prime} is below 2"
  unless n8.toNat = fieldSizeFor prime do throw s!"{n8} bytes is not the field size of {prime}"
  return (n8, prime)

/-! ## `.r1cs` -/

/-- The header, with room for the inputs after ONE. -/
def readHeader : Reader Header := do
  let (n8, prime) ← readPrime
  let nWires ← readU32
  let nPubOut ← readU32
  let nPubIn ← readU32
  let nPrvIn ← readU32
  unless nPubOut.toNat + nPubIn.toNat + nPrvIn.toNat < nWires.toNat do
    throw "the inputs do not fit after ONE"
  let nLabels ← readU64
  let mConstraints ← readU32
  return ⟨n8, prime, nWires, nPubOut, nPubIn, nPrvIn, nLabels, mConstraints⟩

/-- `n` terms after `acc`, each a wire below `nWires` and above the one before, with a coefficient
below `prime`. -/
def readTerms (n8 nWires prime : ℕ) : ℕ → Array (UInt32 × ℕ) → Reader (Array (UInt32 × ℕ))
  | 0, acc => pure acc
  | n + 1, acc => do
    let wire ← readU32
    let coeff ← readField (n8 / 8)
    unless wire.toNat < nWires do throw s!"wire {wire} is not below {nWires}"
    if let some (last, _) := acc.back? then
      unless last.toNat < wire.toNat do throw s!"wire {wire} is not above wire {last}"
    unless coeff < prime do throw s!"coefficient {coeff} is not below the prime"
    readTerms n8 nWires prime n (acc.push (wire, coeff))

/-- A linear combination, its number of terms then the terms. -/
def readLC (n8 nWires prime : ℕ) : Reader (UInt32 × Array (UInt32 × ℕ)) := do
  let n ← readU32
  return (n, ← readTerms n8 nWires prime n.toNat #[])

/-- A constraint, its three linear combinations. -/
def readConstraint (n8 nWires prime : ℕ) : Reader Constraint := do
  let (nA, a) ← readLC n8 nWires prime
  let (nB, b) ← readLC n8 nWires prime
  let (nC, c) ← readLC n8 nWires prime
  return ⟨nA, nB, nC, a, b, c⟩

/-- The R1CS that `bytes` hold. -/
def readR1CS (bytes : ByteArray) : Except String R1CSv1 := do
  let sections ← readSections "r1cs" 1 [1, 2, 3] bytes.data.toList
  let h ← parseAll readHeader (← sectionOf sections 1)
  let row := readConstraint h.fieldElemSize.toNat h.nWires.toNat h.prime
  let constraints ← parseAll (readArray row h.mConstraints.toNat #[]) (← sectionOf sections 2)
  let labels ← parseAll (readArray readU64 h.nWires.toNat #[]) (← sectionOf sections 3)
  return ⟨h, constraints, labels, (), ()⟩

/-! ## `.wtns` -/

/-- A value below `prime`. -/
def readValue (n8 prime : ℕ) : Reader ℕ := do
  let v ← readField (n8 / 8)
  unless v < prime do throw s!"value {v} is not below the prime"
  return v

/-- The witness that `bytes` hold. -/
def readWtns (bytes : ByteArray) : Except String Witness := do
  let sections ← readSections "wtns" 2 [1, 2] bytes.data.toList
  let (n8, prime, nVars) ← parseAll (do
    let (n8, prime) ← readPrime
    return (n8, prime, ← readU32)) (← sectionOf sections 1)
  let values ← parseAll (readArray (readValue n8.toNat prime) nVars.toNat #[])
    (← sectionOf sections 2)
  return ⟨n8, prime, nVars, values⟩

/-! ## The meaning -/

/-- The R1CS that `bytes` hold is satisfied by `w`. -/
def FileSat (p : ℕ) (bytes : ByteArray) (w : ℕ → ZMod p) : Prop :=
  ∃ r, readR1CS bytes = .ok r ∧ r.Sat w

/-- The R1CS that `bytes` hold accepts `pub` on its public wires. -/
def FileAccepts (p : ℕ) (bytes : ByteArray) (pub : ℕ → ZMod p) : Prop :=
  ∃ r, readR1CS bytes = .ok r ∧ r.Accepts pub

/-- Both files read, the witness has the R1CS's prime and one value per wire, and its values
satisfy the R1CS. -/
def FileWitness (p : ℕ) (r1csBytes wtnsBytes : ByteArray) : Prop :=
  ∃ r wt, readR1CS r1csBytes = .ok r ∧ readWtns wtnsBytes = .ok wt ∧
    wt.prime = r.header.prime ∧ wt.nVars = r.header.nWires ∧
    r.Sat fun i ↦ ((wt.elements[i]?.getD 0 : ℕ) : ZMod p)

end Clap.SoundComplete
