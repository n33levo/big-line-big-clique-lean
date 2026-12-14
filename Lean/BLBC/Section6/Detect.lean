import BLBC.Section6.Probes
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Detection of positive signed mass by a prescribed countable family
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Metric BoundedContinuousFunction
noncomputable section

theorem detect_positive {μ : Measure ℝ} [IsFiniteMeasure μ] {U : Set ℝ} (hu : IsOpen U)
    {g : ℝ → ℝ} (hm : Measurable g) (hg : Integrable g μ)
    (hp : 0 < μ (U ∩ {x | 0 < g x})) :
    ∃ i, tsupport (⇑(probe i)) ⊆ U ∧ 0 < ∫ x, probe i x * g x ∂μ := by
  have hs := hu.measurableSet.inter (measurableSet_lt measurable_const hm :
    MeasurableSet {x | 0 < g x})
  obtain ⟨K,hk,hc,hpos⟩ := hs.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) hp
  have hK := hc.measurableSet
  have hI : 0 < ∫ x, K.indicator g x ∂μ := by
    have hn : 0 ≤ K.indicator g := by
      intro x
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]
        exact le_of_lt (hk hx).2
      · rw [Set.indicator_of_notMem hx]; exact le_rfl
    apply (integral_pos_iff_support_of_nonneg hn (hg.indicator hK)).mpr
    apply hpos.trans_le (measure_mono ?_)
    intro x hx
    rw [Function.mem_support,Set.indicator_of_mem hx]
    exact (show 0 < g x from (hk hx).2).ne'
  obtain ⟨i,hi,he⟩ := probe_approx hc (nonempty_of_measure_ne_zero hpos.ne')
  have ht : Tendsto (fun n => ∫ x, probe (i n) x * g x ∂μ) atTop
      (𝓝 (∫ x, K.indicator g x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
    · exact fun n => ((probe (i n)).continuous.measurable.mul hm).aestronglyMeasurable
    · exact hg.norm
    · intro n
      filter_upwards with x
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (probe_mem _ _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (probe_mem _ _).2
    · filter_upwards with x
      have h : ind K x * g x = K.indicator g x := by
        by_cases hx : x ∈ K <;> simp [ind,hx]
      rw [← h]
      exact (hi x).mul_const _
  obtain ⟨V,hv,hkv,hvu⟩ := hc.exists_isOpen_closure_subset (hu.mem_nhdsSet.mpr (fun _ h => (hk h).1))
  obtain ⟨n,hn,hgain⟩ := ((he V hv hkv).and (ht.eventually_const_lt hI)).exists
  exact ⟨i n,(closure_mono hn).trans hvu,hgain⟩

end
end BLBC.Sweep
