import BLBC.Section8.Average

/-!
# No loss of intensity near the abscissa diagonal

The limiting expected measure is dominated by the target law.
Equality for the single gap test makes the difference vanish,
since the target law charges only strictly ordered endpoints.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open BoundedContinuousFunction

variable {σ τ : Measure View} [IsFiniteMeasure τ]
  {π : ProbabilityMeasure Process} {ρ : ℕ → ProbabilityMeasure Process} {L : ℕ}

lemma value_one (σ : Measure View) : value σ (1 : View →ᵇ ℝ) = σ Set.univ := by
  simp [value]

lemma dominated (h : ∀ F : View →ᵇ ℝ, (∀ z, 0 ≤ F z) → value σ F ≤ value τ F) :
    σ ≤ τ := by
  let _ := TopologicalSpace.metrizableSpaceMetric View
  have hb := h 1 (fun _ => zero_le_one)
  rw [value_one,value_one] at hb
  let _ : IsFiniteMeasure σ := ⟨lt_of_le_of_lt hb (measure_lt_top _ _)⟩
  apply measure_le_tests
  intro F hp _
  have he := h F hp
  rw [value_integral _ (F.integrable σ) hp,value_integral _ (F.integrable τ) hp,
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg hp)] at he
  exact he


end
end BLBC.Sweep.Local
