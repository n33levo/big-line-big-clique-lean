import Manuscript.Tails
/-! §10.2. Uniform control of the high-count tails and passage to
expectations. All the high-count estimates hold under any realization
of the finite laws. -/
namespace BLBC.Sweep.Local.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 950000

variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}

open BoundedContinuousFunction
variable {τ : Measure View} [IsFiniteMeasure τ]
  {π : ProbabilityMeasure Process} {ρ : ℕ → ProbabilityMeasure Process} {L : ℕ}

def SmallTails (ρ : ℕ → ProbabilityMeasure Process) :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧
    ∀ᶠ n in atTop, ∀ r ≥ K, value (ρ n : Measure Process) (tail r) ≤ ε

lemma small_tails
    (hi : ∀ F : View →ᵇ ℝ, (∀ z, 0 ≤ F z) →
      Tendsto (fun n => value (ρ n : Measure Process) (observe F)) atTop (𝓝 (value τ F)))
    (hs : ∀ᵐ z ∂τ, 0 < gap z)
    (hb : ∀ᶠ n in atTop, ∀ᵐ ω ∂(ρ n : Measure Process), observe gap ω ≤ capacity L 1) :
    SmallTails ρ := by
  intro ε he
  have h₀ := (short_lim hs).add (short_lim hs)
  rw [add_zero] at h₀
  obtain ⟨k,hk⟩ := (h₀.eventually_lt_const he).exists
  have h := hi (short k) (short_pos k)
  refine ⟨2*k*capacity L 1,mul_nonneg (by positivity) measureReal_nonneg,?_⟩
  filter_upwards [hb,(h.add h).eventually_lt_const hk] with n hn hn' r hr
  exact (tail_bound k hr hn).trans hn'.le

omit [IsFiniteMeasure τ] in
lemma ui_passage (ht : Tendsto ρ atTop (𝓝 π))
    (hf : ∀ᵐ ω ∂(π : Measure Process), finiteLists ω)
    (hi : Tendsto (fun n => value (ρ n : Measure Process) X) atTop (𝓝 (τ Set.univ)))
    (hu : SmallTails ρ) : τ Set.univ ≤ value (π : Measure Process) X := by
  let _ := TopologicalSpace.metrizableSpaceMetric Process
  have hh (ε : ℝ≥0∞) (hε : 0 < ε) : τ Set.univ ≤ value (π : Measure Process) X + ε := by
    obtain ⟨K,hK,h⟩ := hu ε hε
    have ht' := truncated_limit ht X_meas X_pos
      (hf.mono fun _ hw => observe_cont hw (1 : View →ᵇ ℝ).continuous) hK
    refine (le_of_tendsto_of_tendsto hi (ht'.add_const ε) ?_).trans
      (add_le_add_left (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (min_le_left _ _)) ε)
    filter_upwards [h] with n hn
    exact (truncate_bound K _).trans (add_le_add_right (hn K le_rfl) _)
  have he := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat)
  have lim := he.const_add (value (π : Measure Process) X)
  rw [ENNReal.ofReal_zero,add_zero] at lim
  exact ge_of_tendsto lim (.of_forall fun n => hh (ENNReal.ofReal (1/((n:ℝ)+1))) (ENNReal.ofReal_pos.mpr (one_div_pos.mpr (by positivity : (0:ℝ) < n + 1))))

theorem no_loss (ht : Tendsto ρ atTop (𝓝 π))
    (hf : ∀ᵐ ω ∂(π : Measure Process), finiteLists ω)
    (hi : ∀ F : View →ᵇ ℝ, (∀ z, 0 ≤ F z) →
      Tendsto (fun n => value (ρ n : Measure Process) (observe F)) atTop (𝓝 (value τ F)))
    (hs : ∀ᵐ z ∂τ, 0 < gap z)
    (hb : ∀ᶠ n in atTop, ∀ᵐ ω ∂(ρ n : Measure Process), observe gap ω ≤ capacity L 1) :
    average π = τ := by
  have hd : average π ≤ τ := dominated fun F hp => expectation_le ht hf hp (hi F hp)
  let : IsFiniteMeasure (average π) := ⟨(hd _).trans_lt (measure_lt_top _ _)⟩
  refine Measure.eq_of_le_of_measure_univ_eq hd (le_antisymm (hd _) ?_)
  have h := hi 1 (fun _ => zero_le_one)
  rw [value_one] at h
  rw [← value_one (average π),average_value π (1 : View →ᵇ ℝ).continuous.measurable
    (fun _ => zero_le_one)]
  exact ui_passage ht hf h (small_tails hi hs hb)

end
end BLBC.Sweep.Local.Manuscript
