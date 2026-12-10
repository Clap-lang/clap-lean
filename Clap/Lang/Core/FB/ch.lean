import Clap.Lang.Core.F.mkAdd
import Clap.Lang.Core.F.mkMul
import Clap.Lang.Core.F.mkSub
namespace Clap.Lang.FB

variable {p : ℕ}

/-- `Ch(e, f, g) = (e AND f) ⊕ (NOT e AND g) = g + e·(f − g)` -/
def ch (e f g : FB p) : ClapM p (FB p) := do
  g + (←e * (←f - g))

namespace ch

lemma convertsM
  [p.AtLeastTwo]
  {state : ClapMState p}
  {e f g : FB p}
  {e_val f_val g_val : Bool}
  (h_e : Converts FB.conversion state e e_val)
  (h_f : Converts FB.conversion state f f_val)
  (h_g : Converts FB.conversion state g g_val)
:
  ConvertsM FB.conversion (ch e f g) state ((e_val && f_val) ^^ (!e_val && g_val)) True
:= by
  unfold ch
  have h_e_f := F.converts_of_FB_converts h_e
  have h_f_f := F.converts_of_FB_converts h_f
  have h_g_f := F.converts_of_FB_converts h_g
  step mkSub.convertsM h_f_f h_g_f as diff
  step mkMul.convertsM h_e_f h_diff as prod
  have h_add := FB.convertsM_of_F_convertsM (mkAdd.convertsM h_g_f h_prod)
  apply convertsM_of_convertsM (h_add _)
  . cases e_val <;> cases f_val <;> cases g_val <;> simp
  . trivial
  . cases e_val <;> cases f_val <;> cases g_val <;> simp

end Clap.Lang.FB.ch
