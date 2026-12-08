import Clap.SoundComplete.Stages.ToCs

/-! S3, `toWg`. The witness generator writes the honest trace. -/

namespace Clap.SoundComplete

variable {p : ℕ}

/-- When every gate reads allocated refs the witness generator writes the honest trace on every
input. -/
theorem toWg_run? [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) (x : Vector (ZMod p) n) :
    (circuit.toWg σ n).run? x = .ok (honestTrace circuit σ x.toArray) := by
  sorry

/-- A run that succeeds starts with its inputs. -/
theorem run?_inputs [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    {x : Vector (ZMod p) n} {T : Array (ZMod p)} (h : (circuit.toWg σ n).run? x = .ok T) :
    ∀ i (hi : i < n), T[i]? = some x[i] := by
  sorry

end Clap.SoundComplete
