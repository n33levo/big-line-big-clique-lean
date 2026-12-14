import BLBC.Section6.Span
import BLBC.Section5.Atoms

/-!
# Coordinates on the cone between the two extreme directions

The middle column is scaled to have coefficients (1,1). The ratio of
the second coefficient to the sum is the desired horizontal coordinate.
-/
namespace BLBC.Sweep
open MeasureTheory Filter Set
noncomputable section

def coeffL (m v d : Pt) := det2 d v / det2 m v
def coeffR (u m d : Pt) := det2 u d / det2 u m
def weight (u m v d : Pt) := coeffL m v d + coeffR u m d
def ratio (u m v d : Pt) := coeffR u m d / weight u m v d
def cutDirection (u m v : Pt) (a b : ℝ) : Pt :=
  (a * v.2 / det2 m v - b * u.2 / det2 u m, b * u.1 / det2 u m - a * v.1 / det2 m v)

theorem dot_cut (u m v d : Pt) (a b : ℝ) :
    dot d (cutDirection u m v a b) = coeffL m v d * a + coeffR u m d * b := by
  unfold dot cutDirection coeffL coeffR
  simp only [div_eq_mul_inv]
  unfold det2
  ring

lemma dot_diagonal (u m v d : Pt) :
    dot d (cutDirection u m v 1 1) = weight u m v d := by
  rw [dot_cut,mul_one,mul_one,weight]

variable {u m v d e : Pt}

lemma dot_middle (h₁ : 0 < det2 u m) (h₂ : 0 < det2 m v) (a b : ℝ) :
    dot m (cutDirection u m v a b) = a+b := by
  rw [dot_cut,coeffL,coeffR,div_self h₁.ne',div_self h₂.ne',one_mul,one_mul]

lemma dot_left (u m v : Pt) (a b : ℝ) :
    dot u (cutDirection u m v a b) = (det2 u v / det2 m v) * a := by
  rw [dot_cut,coeffL,coeffR,det2_self,zero_div,zero_mul,add_zero]

lemma dot_right (u m v : Pt) (a b : ℝ) :
    dot v (cutDirection u m v a b) = (det2 u v / det2 u m) * b := by
  rw [dot_cut,coeffL,coeffR,det2_self,zero_div,zero_mul,zero_add]

lemma coeff_det (u m v d e : Pt) :
    coeffL m v d * coeffR u m e - coeffR u m d * coeffL m v e =
      det2 d e * det2 u v / (det2 m v * det2 u m) := by
  rw [det2_plucker u d e v]
  unfold coeffL coeffR
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma weight_pos (hu : 0 < det2 u v) (h₁ : 0 < det2 u m) (h₂ : 0 < det2 m v)
    (hd : d ≠ 0) (hl : 0 ≤ det2 u d) (hr : 0 ≤ det2 d v) :
    0 < weight u m v d := by
  have h : det2 u d ≠ 0 ∨ det2 d v ≠ 0 := by
    by_contra! h
    apply hd
    apply eq_zero_of_det2 hu.ne' h.1
    have h' := h.2
    unfold det2 at *
    linarith
  unfold weight coeffL coeffR
  rcases h with h|h
  · exact add_pos_of_nonneg_of_pos (div_nonneg hr h₂.le) (div_pos (lt_of_le_of_ne hl h.symm) h₁)
  · exact add_pos_of_pos_of_nonneg (div_pos (lt_of_le_of_ne hr h.symm) h₂) (div_nonneg hl h₁.le)

lemma ratio_mem (h₁ : 0 < det2 u m) (h₂ : 0 < det2 m v)
    (hd : 0 < weight u m v d) (hl : 0 ≤ det2 u d) (hr : 0 ≤ det2 d v) :
    ratio u m v d ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (div_nonneg hl h₁.le) hd.le,(div_le_one hd).mpr ?_⟩
  exact le_add_of_nonneg_left (div_nonneg hr h₂.le)

lemma ratio_lt (hu : 0 < det2 u v) (h₁ : 0 < det2 u m) (h₂ : 0 < det2 m v)
    (hd : 0 < weight u m v d) (he : 0 < weight u m v e) (hde : 0 < det2 d e) :
    ratio u m v d < ratio u m v e := by
  have h := (coeff_det u m v d e).trans_gt (div_pos (mul_pos hde hu) (mul_pos h₂ h₁))
  apply (div_lt_div_iff₀ hd he).mpr
  unfold weight
  linarith only [h]

lemma dot_ratio (hp : 0 < weight u m v d) (a b : ℝ) :
    dot d (cutDirection u m v a b) =
      weight u m v d * ((1 - ratio u m v d)*a + ratio u m v d*b) := by
  rw [dot_cut,ratio]
  field_simp
  unfold weight
  ring

lemma weight_cont (u m v : Pt) : Continuous (weight u m v) := by
  unfold weight coeffL coeffR det2
  fun_prop

lemma ratio_meas (u m v : Pt) : Measurable (ratio u m v) := by
  have h := (weight_cont u m v).measurable
  unfold ratio coeffR det2
  fun_prop

end
end BLBC.Sweep
