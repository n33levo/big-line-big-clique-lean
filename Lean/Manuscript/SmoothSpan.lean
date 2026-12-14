import Manuscript.Strip
import BLBC.Section10.Hilbert

/-! §14. Joint smoothness as a function of (intercept,slope) with values
in the two-dimensional span in L². Gram recovery of the coordinates. -/
namespace BLBC.Sweep.Fields.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Second
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 2400

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {f w : Pt → Pt} {n : ℕ}

def moments (ξ : Measure ℝ) (F : Hilbert ξ) : Pt :=
  (∫ x, F x ∂ξ, ∫ x, x * F x ∂ξ)

theorem gram_recovery (hu : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1)
    {F : Hilbert ξ} {p : Pt} (h : ∀ᵐ x ∂ξ, F x = line p x) :
    inverse ξ (moments ξ F) = p := by
  have h₁ : Integrable (fun x : ℝ => x) ξ := integrable_on_unit hu continuous_id
  have h₂ : Integrable (fun x : ℝ => x^2) ξ := integrable_on_unit hu (by fun_prop)
  have e : moments ξ F = linear ξ p := by
    ext
    · change (∫ x, F x ∂ξ) = p.1 + p.2 * meanX ξ
      rw [integral_congr_ae h]
      unfold line meanX
      rw [integral_add (integrable_const _) (h₁.const_mul _),integral_const,
        integral_const_mul,probReal_univ,one_smul]
    · change (∫ x, x * F x ∂ξ) = p.1 * meanX ξ + p.2 * momentXX ξ
      have e : ∀ᵐ x ∂ξ, x * F x = p.1*x + p.2*x^2 := by
        filter_upwards [h] with x hx
        rw [hx,line]
        ring
      rw [integral_congr_ae e,integral_add (h₁.const_mul _) (h₂.const_mul _),
        integral_const_mul,integral_const_mul]
      rfl
  rw [e,inverse_left (det_pos hu)]


end
end BLBC.Sweep.Fields.Manuscript
