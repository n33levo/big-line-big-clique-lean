import Manuscript.Gradients

/-! Page 11. For smooth fields the mixed terms cancel identically.
Integrate the remaining divergence against the compactly supported test. -/
namespace BLBC.Sweep.Jacobian.Manuscript
open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped NNReal ENNReal Convolution ContDiff
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 3200
variable {f g φ : Pt → ℝ} {C D K : ℝ≥0} {v : Pt}
attribute [local instance] haar

def current (f g : Pt → ℝ) (w x : Pt) := f x * part g w x

lemma part_smooth (hg : ContDiff ℝ ∞ g) (w) : ContDiff ℝ ∞ (part g w) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma current_smooth (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w) :
    ContDiff ℝ ∞ (current f g w) := hf.mul (part_smooth hg w)

lemma product (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v w x : Pt) :
    part (current f g w) v x = part f v x * part g w x +
      f x * fderiv ℝ (fderiv ℝ g) x v w := by
  have h₁ := (hf.differentiable (by simp) x).hasFDerivAt
  have h₂ := ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have h₃ := h₂.clm_apply (hasFDerivAt_const (𝕜 := ℝ) w x)
  unfold current part
  change fderiv ℝ (f * fun y => fderiv ℝ g y w) x v = _
  rw [(h₁.mul h₃).fderiv]
  simp
  <;> ring

theorem cancellation (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Pt) :
    det2 (partials f x) (partials g x) =
      part (current f g e₂) e₁ x - part (current f g e₁) e₂ x := by
  have hs := (hg.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  rw [product hf hg,product hf hg,hs e₁ e₂]
  unfold det2 partials part e₁ e₂
  dsimp
  ring

lemma int_part (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hf : ContDiff ℝ ∞ f) (v) : Integrable (fun x => φ x * part f v x) :=
  (hφ.continuous.mul (part_smooth hf v).continuous).integrable_of_hasCompactSupport hs.mul_right

lemma parts (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hf : ContDiff ℝ ∞ f) (v) :
    (∫ x, φ x * part f v x) = -∫ x, part φ v x * f x := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable _
    (int_part hφ hs hf v) ((hφ.continuous.mul hf.continuous).integrable_of_hasCompactSupport hs.mul_right)
    (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hf.differentiable (by simp) x)
  exact ((part_smooth hφ v).continuous.mul hf.continuous).integrable_of_hasCompactSupport
    (hs.fderiv_apply ℝ v).mul_right

theorem smooth_divergence (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    pairing φ f g = -(∫ x, part φ e₁ x * current f g e₂ x) +
      (∫ x, part φ e₂ x * current f g e₁ x) := by
  unfold pairing
  simp_rw [cancellation hf hg,mul_sub]
  rw [integral_sub (int_part hφ hs (current_smooth hf hg e₂) e₁)
    (int_part hφ hs (current_smooth hf hg e₁) e₂),
    parts hφ hs (current_smooth hf hg _) _,parts hφ hs (current_smooth hf hg _) _,sub_neg_eq_add]

end
end BLBC.Sweep.Jacobian.Manuscript
