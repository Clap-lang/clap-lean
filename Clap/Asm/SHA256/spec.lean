import Mathlib.Data.BitVec

/-
Top level spec. The circuits implementing this are in `SHA256/Gadgets/...`.
-/

namespace Clap.Spec.SHA256

/-- `σ₀(x) = ROTR7(x) ⊕ ROTR18(x) ⊕ SHR3(x)` -/
def lowerSigma0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ x >>> 3

/-- `σ₁(x) = ROTR17(x) ⊕ ROTR19(x) ⊕ SHR10(x)` -/
def lowerSigma1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ x >>> 10

/-- `Σ₀(x) = ROTR2(x) ⊕ ROTR13(x) ⊕ ROTR22(x)` -/
def upperSigma0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

/-- `Σ₁(x) = ROTR6(x) ⊕ ROTR11(x) ⊕ ROTR25(x)` -/
def upperSigma1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

def Ch (e f g : BitVec 32) : BitVec 32 := (e &&& f) ^^^ (~~~e &&& g)

def Maj (a b c : BitVec 32) : BitVec 32 := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

def sha256Round (state : Vector (BitVec 32) 8) (k w : BitVec 32) : Vector (BitVec 32) 8 :=
  let a := state[0]; let b := state[1]; let c := state[2]; let d := state[3]
  let e := state[4]; let f := state[5]; let g := state[6]; let h := state[7]
  let t1 := h + upperSigma1 e + Ch e f g + k + w
  let t2 := upperSigma0 a + Maj a b c
  #v[t1 + t2, a, b, c, d + t1, e, f, g]

def messageSchedule (block : Vector (BitVec 32) 16) : Vector (BitVec 32) 64 :=
  let init : Vector (BitVec 32) 64 :=
    Vector.ofFn fun i ↦ if h : i.val < 16 then block[i.val] else 0
  Fin.foldl 48 (init := init) fun w (i : Fin 48) ↦
    let j := i.val + 16
    let wj := (lowerSigma1 w[j - 2] + w[j - 7]) + (lowerSigma0 w[j - 15] + w[j - 16])
    w.set j wj

-- Round constants: first 32 bits of the fractional parts of cube roots of first 64 primes
def K : Vector UInt32 64 := #v[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
  0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
  0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
  0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
  0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
  0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
  0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
  0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
  0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

-- Apply 64 rounds of SHA-256 to the state using the message schedule
def sha256Rounds (state : Vector (BitVec 32) 8) (w : Vector (BitVec 32) 64) :
  Vector (BitVec 32) 8
:=
  Fin.foldl 64 (fun s i => sha256Round s K[i].toBitVec w[i]) state

-- Process one 512-bit block (16 big-endian 32-bit words)
def compressBlock
  (state : Vector (BitVec 32) 8)
  (block : Vector (BitVec 32) 16) :
  Vector (BitVec 32) 8
:=
  let w := messageSchedule block
  let state' := sha256Rounds state w
  Vector.ofFn fun i => state[i] + state'[i]

end Clap.Spec.SHA256
