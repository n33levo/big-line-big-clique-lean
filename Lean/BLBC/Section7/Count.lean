import BLBC.Section7.Partners

/-!
# Double counting the high-velocity anchors

At fixed partner j the admissible blockers all lie in a horizontal
strip through j. A blocker can account for at most L anchors. Thus
a second use of the strip bound replaces the near-diagonal product
estimate.
-/
namespace BLBC.Sweep
open Finset Classical
noncomputable section

def fast (P : Finset Pt) (w : Pt → Pt) (K : ℝ) := P.filter fun i => K < ‖w i‖

variable {P S : Finset Pt} {j : Pt} {L t Δ B C : ℕ} {γ δ : ℝ}


end
end BLBC.Sweep
