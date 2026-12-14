import BLBC.Section6.Empirical

/-!
# Portmanteau bounds from counts of labels
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Finset Classical
open scoped ENNReal
noncomputable section

variable {E : Type} [MeasurableSpace E] [MetricSpace E] [BorelSpace E] [Nonempty E]
  {S T : ℕ → Finset Pt} {g : ℕ → Pt → E} {μ : ProbabilityMeasure E} {V : Set E} {c : ℝ}

theorem empirical_closed (hμ : Tendsto (fun n => empirical (S n) (g n)) atTop (𝓝 μ))
    (hs : ∀ᶠ n in atTop, (S n).Nonempty) (hv : IsClosed V)
    (ht : Tendsto (fun n => ((T n).card:ℝ) / (S n).card) atTop (𝓝 c))
    (h : ∀ᶠ n in atTop, ∀ p ∈ T n, p ∈ S n ∧ g n p ∈ V) :
    c ≤ (μ : Measure E).real V := by
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
  rw [← (ENNReal.tendsto_ofReal ht).limsup_eq]
  refine le_trans ?_ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ hv)
  refine limsup_le_limsup ?_
  filter_upwards [h,hs] with n hn hne
  rw [empirical_apply hne hv.measurableSet]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card fun p hp => mem_filter.mpr (hn p hp))) (Nat.cast_nonneg _))

theorem empirical_open (hμ : Tendsto (fun n => empirical (S n) (g n)) atTop (𝓝 μ))
    (hs : ∀ᶠ n in atTop, (S n).Nonempty) (hv : IsOpen V)
    (ht : Tendsto (fun n => ((T n).card:ℝ) / (S n).card) atTop (𝓝 c))
    (h : ∀ᶠ n in atTop, ∀ p ∈ S n, g n p ∈ V → p ∈ T n) :
    (μ : Measure E).real V ≤ c := by
  have hc : 0 ≤ c := ge_of_tendsto ht (Eventually.of_forall fun _ => by positivity)
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc).mp
  rw [← (ENNReal.tendsto_ofReal ht).liminf_eq]
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hv).trans ?_
  refine liminf_le_liminf ?_
  filter_upwards [h,hs] with n hn hne
  rw [empirical_apply hne hv.measurableSet]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card fun p hp => hn p (mem_filter.mp hp).1 (mem_filter.mp hp).2))
    (Nat.cast_nonneg _))

theorem support_sequence (hμ : Tendsto (fun n => empirical (S n) (g n)) atTop (𝓝 μ))
    (hs : ∀ᶠ n in atTop, (S n).Nonempty) {x : E} (hx : x ∈ (μ : Measure E).support) :
    ∃ (j : ℕ → ℕ) (p : ℕ → Pt), Tendsto j atTop atTop ∧
      (∀ n, p n ∈ S (j n)) ∧ Tendsto (fun n => g (j n) (p n)) atTop (𝓝 x) := by
  let d := fun n : ℕ => 1/(n+1:ℝ)
  have hd (n) : 0 < d n := by unfold d; positivity
  have hl : Tendsto d atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)
  have he (n : ℕ) : ∃ j ≥ n, ∃ p ∈ S j, g j p ∈ Metric.ball x (d n) := by
    have hp := (Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds _ (hd n))
    have hpos := hp.trans_le
      (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ Metric.isOpen_ball)
    obtain ⟨j,hj,hne,h⟩ := ((eventually_ge_atTop n).and
      (hs.and (eventually_lt_of_lt_liminf hpos))).exists
    exact ⟨j,hj,empirical_mem hne Metric.isOpen_ball.measurableSet h⟩
  choose j hj p hp h using he
  refine ⟨j,p,tendsto_atTop_mono hj tendsto_id,hp,Metric.tendsto_nhds.mpr ?_⟩
  intro δ hδ
  filter_upwards [hl.eventually_lt_const hδ] with n hn
  exact (Metric.mem_ball.mp (h n)).trans hn

end
end BLBC.Sweep
