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

lemma gap_identifies (hd : σ ≤ τ) (hs : ∀ᵐ z ∂τ, 0 < gap z)
    (he : value σ gap = value τ gap) : σ = τ := by
  let _ : IsFiniteMeasure σ := ⟨lt_of_le_of_lt (hd _) (measure_lt_top _ _)⟩
  have hf : value σ gap ≠ ∞ := by
    rw [value_integral _ (show Integrable gap σ from gapTest.integrable σ) gap_nonneg]
    exact ENNReal.ofReal_ne_top
  have hz : value (τ-σ) gap = 0 := by
    apply (ENNReal.add_left_inj hf).mp
    rw [zero_add]
    change (∫⁻ z, ENNReal.ofReal (gap z) ∂(τ-σ)) + (∫⁻ z, ENNReal.ofReal (gap z) ∂σ) = _
    rw [← lintegral_add_measure,Measure.sub_add_cancel_of_le hd]
    exact he.symm
  have ha := (lintegral_eq_zero_iff gap_cont.measurable.ennreal_ofReal).mp hz
  have h₀ : τ-σ = 0 := by
    apply ae_eq_bot.mp
    apply empty_mem_iff_bot.mp
    filter_upwards [ha,hs.filter_mono (ae_mono (show τ-σ ≤ τ from Measure.sub_le))] with z h h'
    exact ((ENNReal.ofReal_pos.mpr h').ne' h).elim
  simpa [h₀] using Measure.sub_add_cancel_of_le hd

theorem no_loss (ht : Tendsto ρ atTop (𝓝 π))
    (hf : ∀ᵐ ω ∂(π : Measure Process), finiteLists ω)
    (hi : ∀ F : View →ᵇ ℝ, (∀ z, 0 ≤ F z) →
      Tendsto (fun n => value (ρ n : Measure Process) (observe F)) atTop (𝓝 (value τ F)))
    (hs : ∀ᵐ z ∂τ, 0 < gap z)
    (hb : ∀ᶠ n in atTop, ∀ᵐ ω ∂(ρ n : Measure Process), observe gap ω ≤ capacity L 1) :
    average π = τ :=
  gap_identifies (dominated fun F hp => expectation_le ht hf hp (hi F hp)) hs
    (expectation_gap ht hf (hi gapTest gap_nonneg) hb)

end
end BLBC.Sweep.Local

