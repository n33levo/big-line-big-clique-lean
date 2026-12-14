import BLBC.Section7.Strips
import BLBC.Section7.Sequence

/-!
# The motion equation brings the blocker close in height to its partner
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Set
noncomputable section

def unitV (v : Pt) := ‖v‖⁻¹ • v

lemma unitV_norm {v : Pt} (h : 0 < ‖v‖) : ‖unitV v‖ = 1 := by
  rw [unitV,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']

lemma square_diff {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |x-y| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]


variable {P : Finset Pt} {w : Pt → Pt} {i j s : Pt} {δ γ t : ℝ}


end
end BLBC.Sweep
