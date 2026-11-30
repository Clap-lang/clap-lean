import Clap.Compiler.Opt.UnionFind.Basic

/-!
# Overlapping gates

gates of one kind that share outputs on equal operands, and the rule for each kind.
-/

namespace Clap.Opt

variable {p : ℕ} [Fact (Nat.Prime p)]

namespace UnionFind

/-- The outputs two gates of one kind share when their operands are equal. -/
structure Overlap where
  /-- slot `i` of the first gate equals slot `j` of the second -/
  equal : Array (ℕ × ℕ) := #[]
  /-- slots of the first gate that are 0 -/
  zeroFirst : Array ℕ := #[]
  /-- slots of the second gate that are 0 -/
  zeroSecond : Array ℕ := #[]

/-- The outputs two gates share on equal operands. Two num2bits of different widths share the low
bits, and the high bits of the wider one are 0. -/
def overlapRule : Gate → Gate → Option Overlap
  | .num2bits w₁ _, .num2bits w₂ _ =>
    if w₁ == w₂ then none
    else some { equal := foldRange 0 (min w₁ w₂) #[] fun a i ↦ a.push (i, i)
                zeroFirst := foldRange w₂ w₁ #[] fun a i ↦ a.push i
                zeroSecond := foldRange w₁ w₂ #[] fun a i ↦ a.push i }
  | _, _ => none

/-- Whether `overlapRule` can match the gate, only num2bits today. -/
def hasOverlapRule : Gate → Bool
  | .num2bits .. => true
  | _ => false

/-- Each gate shares with every earlier gate of its kind on the same operand keys the outputs that
`overlapRule` names. -/
def overlap : GateFinder p where
  readsIds := true
  State := Std.HashMap (ℕ × List ℕ) (Array (Gate × ℕ × ℕ))
  init := {}
  step _ view earlier :=
    if !hasOverlapRule view.gate || !forced (p := p) view.gate then (#[], earlier) else
    let key := ((shape view.gate).1, view.ids)
    let entry := (view.gate, view.index, view.start)
    match earlier.getThenInsertIfNew? key #[entry] with
    | (none, earlier) => (#[], earlier)
    | (some before, earlier) =>
      let eqs := foldIdx before #[] fun eqs (gate, g, start) _ ↦
        match overlapRule gate view.gate with
        | some o =>
          let why := Why.overlap view.index g
          let eqs := foldIdx o.equal eqs fun eqs (i, j) _ ↦
            eqs.push ⟨[(start + i, 1), (view.start + j, -1)], why⟩
          let eqs := foldIdx o.zeroFirst eqs fun eqs i _ ↦ eqs.push ⟨[(start + i, 1)], why⟩
          foldIdx o.zeroSecond eqs fun eqs j _ ↦ eqs.push ⟨[(view.start + j, 1)], why⟩
        | none => eqs
      let known := before.any fun (gate, _, _) ↦ shape gate == shape view.gate
      (eqs, if known then earlier else earlier.insert key (before.push entry))

end UnionFind

end Clap.Opt
