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

end Clap.Spec.SHA256
