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


end
end BLBC.Sweep.Local.Manuscript
