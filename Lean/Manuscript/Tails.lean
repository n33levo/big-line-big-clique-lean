import BLBC.Section8.NoLoss
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! The short-pair estimate in §10.2. Use a continuous tent majorized by
the short-pair indicator, so the finite first moments are available. -/
namespace BLBC.Sweep.Local.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 950000

variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}

open BoundedContinuousFunction
variable {τ : Measure View} [IsFiniteMeasure τ]
  {ρ : ℕ → ProbabilityMeasure Process} {L : ℕ}

def short (k : ℕ) : View →ᵇ ℝ :=
  ofNormedAddCommGroup (fun z => max (1-k*gap z) 0)
    ((continuous_const.sub (continuous_const.mul gap_cont)).max continuous_const) 1 fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ (mul_nonneg (by positivity) (gap_nonneg _))) zero_le_one

lemma short_pos (k : ℕ) (z) : 0 ≤ short k z := le_max_right _ _

lemma short_lim (hs : ∀ᵐ z ∂τ, 0 < gap z) :
    Tendsto (fun k => value τ (short k)) atTop (𝓝 0) := by
  have hb : (∫⁻ _ : View, (1:ℝ≥0∞) ∂τ) ≠ ∞ := by simp
  have hz : (∫⁻ _ : View, (0:ℝ≥0∞) ∂τ) = 0 := by simp
  unfold value
  rw [← hz]
  refine tendsto_lintegral_of_dominated_convergence _ (fun k =>
    (short k).continuous.measurable.ennreal_ofReal) (fun k => .of_forall fun z => ?_) hb ?_
  · exact ENNReal.ofReal_le_one.mpr
      (max_le (sub_le_self _ (mul_nonneg (Nat.cast_nonneg k) (gap_nonneg z))) zero_le_one)
  · filter_upwards [hs] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/gap z))]
      with k hk
    exact (ENNReal.ofReal_eq_zero.mpr
      (max_le (sub_nonpos.mpr ((div_le_iff₀ hz).mp hk)) le_rfl)).symm

def X := observe (1 : View →ᵇ ℝ)
def Y (k : ℕ) := observe (short k)

lemma X_meas : Measurable X := observe_meas (1 : View →ᵇ ℝ).continuous.measurable
lemma X_pos (ω) : 0 ≤ X ω := by unfold X observe; exact sum_nonneg fun _ _ => zero_le_one
lemma Y_pos (k ω) : 0 ≤ Y k ω := by unfold Y observe; exact sum_nonneg fun i _ => short_pos k (view ω i)

lemma split_count (k : ℕ) {ω : Process} (h : observe gap ω ≤ capacity L 1) :
    X ω ≤ k * capacity L 1 + Y k ω := by
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)) (Y k ω))
  unfold X Y observe
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  exact sub_le_iff_le_add'.mp (le_max_left _ _)

def tail (K : ℝ) (ω : Process) := if K < X ω then X ω else 0

lemma twice (k : ℕ) {K : ℝ} (hK : 2*k*capacity L 1 ≤ K)
    {ω : Process} (h : observe gap ω ≤ capacity L 1) : tail K ω ≤ Y k ω + Y k ω := by
  unfold tail
  split
  · linarith [split_count k h]
  · exact add_nonneg (Y_pos _ _) (Y_pos _ _)

lemma tail_bound (k : ℕ) {K : ℝ} (hK : 2*k*capacity L 1 ≤ K)
    {ν : Measure Process} (h : ∀ᵐ ω ∂ν, observe gap ω ≤ capacity L 1) :
    value ν (tail K) ≤ value ν (Y k) + value ν (Y k) := by
  have hm : Measurable (Y k) := observe_meas (short k).continuous.measurable
  unfold value
  rw [← lintegral_add_left hm.ennreal_ofReal]
  refine lintegral_mono_ae (h.mono fun ω hω => ?_)
  rw [← ENNReal.ofReal_add (Y_pos k ω) (Y_pos k ω)]
  exact ENNReal.ofReal_le_ofReal (twice k hK hω)

lemma truncate_bound (K : ℝ) (ν : Measure Process) :
    value ν X ≤ value ν (fun ω => min (X ω) K) + value ν (tail K) := by
  unfold value
  rw [← lintegral_add_left (X_meas.min measurable_const).ennreal_ofReal]
  refine lintegral_mono fun ω => ?_
  unfold tail
  split
  · exact le_add_self
  · rw [min_eq_left (by order)]
    exact le_self_add

end
end BLBC.Sweep.Local.Manuscript
