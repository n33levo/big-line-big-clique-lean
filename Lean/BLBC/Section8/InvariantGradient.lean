import BLBC.Section8.MomentProduct

/-!
# The gradient and the affine displacement formula
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Second

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ] {f : ℝ → ℝ}

def lineMoment (ξ : Measure ℝ) (f : ℝ → ℝ) : Pt := (∫ x, f x ∂ξ, ∫ x, x*f x ∂ξ)

lemma invariant_gradient (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (hf : Continuous f) :
    Sweep.moment (gapProduct ξ (intensityScale ξ)) f = inverse ξ (lineMoment ξ f) := by
  have h₁ : (∫ x, clip x ∂ξ) = meanX ξ := integral_congr_ae (hξ.mono fun _ h => clip_eq h)
  have h₂ : (∫ x, x * clip x ∂ξ) = momentXX ξ := by
    apply integral_congr_ae
    filter_upwards [hξ] with x hx
    rw [clip_eq hx,sq]
  rw [Sweep.moment,bracket_product hξ hf clip.continuous,
    bracket_product hξ continuous_const hf,h₁,h₂,integral_const,probReal_univ,one_smul,
    intensityScale,ENNReal.toReal_ofReal (inv_nonneg.mpr (det_pos hξ).le)]
  simp only [one_mul,mul_one,inverse,lineMoment,meanX,div_eq_mul_inv]
  apply Prod.ext <;> dsimp <;> ring

lemma affine_displacement (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (hf : Continuous f) (h : Pt) :
    evalGrad (inverse ξ (lineMoment ξ f)) (linear ξ h) =
      ∫ x, f x * line h x ∂ξ := by
  have h₁ := integrable_on_unit hξ hf
  have h₂ : Integrable (fun x => x * f x) ξ := integrable_on_unit hξ (by fun_prop)
  have he : (fun x => f x * line h x) = fun x => h.1 * f x + h.2 * (x*f x) := by
    funext x
    unfold line
    ring
  rw [he,integral_add (h₁.const_mul _) (h₂.const_mul _),integral_const_mul,
    integral_const_mul h.2 (fun x => x*f x),evalGrad_apply]
  simp only [inverse,lineMoment,linear]
  have hd := det_pos hξ
  field_simp
  unfold detA
  ring

end
end BLBC.Sweep.Local

