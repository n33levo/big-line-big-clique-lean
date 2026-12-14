import Manuscript.Joint

/-! §10.1. Subsequence representation on a single product probability
space. Disintegrate the couplings over the common first marginal, then
sample every kernel using the same uniform coordinate. -/
namespace BLBC.Manuscript.Coupling
open MeasureTheory ProbabilityTheory Filter Topology Set Metric Classical
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 2600
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ ν : ProbabilityMeasure X} {μn : ℕ → ProbabilityMeasure X}
  {ε : ℝ} {c : ℝ≥0∞} {S : Set X}

variable [StandardBorelSpace X] [Nonempty X]

omit [BorelSpace X] [SecondCountableTopology X] in
lemma sample (γ : Measure (X × X)) (h : γ.fst = μ) :
    ∃ Y : X × unitInterval → X, Measurable Y ∧
      ((μ : Measure X).prod volume).map (fun z => (z.1,Y z)) = γ := by
  let : IsFiniteMeasure γ := ⟨by rw [← Measure.fst_univ,h]; exact measure_lt_top _ _⟩
  obtain ⟨f,hf,hm⟩ := Kernel.exists_measurable_map_eq_unitInterval γ.condKernel
  refine ⟨Function.uncurry f,hf,?_⟩
  calc
    _ = γ.fst ⊗ₘ γ.condKernel := by
      ext s hs
      rw [h,Measure.map_apply (measurable_fst.prodMk hf) hs,
        Measure.prod_apply (hs.preimage (measurable_fst.prodMk hf)),Measure.compProd_apply hs]
      refine lintegral_congr fun x => ?_
      have hm' : Measurable (f x) := hf.comp (measurable_const.prodMk measurable_id)
      rw [← hm,Measure.map_apply hm' (show MeasurableSet (Prod.mk x ⁻¹' s) from hs.preimage (measurable_const.prodMk measurable_id))]
      rfl
    _ = γ := Measure.disintegrate _ _

theorem skorokhod (ht : Tendsto μn atTop (𝓝 μ)) (hk : IsCompact S)
    (hs : ∀ᵐ x ∂(μ : Measure X), x ∈ S) :
    ∃ (j : ℕ → ℕ) (Y : ℕ → X × unitInterval → X), StrictMono j ∧
      (∀ k, Measurable (Y k) ∧ ((μ : Measure X).prod volume).map (Y k) = μn (j k)) ∧
      ∀ᵐ z ∂(μ : Measure X).prod (volume : Measure unitInterval),
        Tendsto (fun k => Y k z) atTop (𝓝 z.1) := by
  obtain ⟨j,γ,hj,hγ⟩ := joint_subseq ht hk hs
  choose Y hY hJ using fun k => sample (γ k) (hγ k).1
  refine ⟨j,Y,hj,fun k => ⟨hY k,?_⟩,?_⟩
  · have e := (hγ k).2.1
    rw [← hJ k,Measure.snd,Measure.map_map measurable_snd (measurable_fst.prodMk (hY k))] at e
    exact e
  let bad := fun k => (fun z => (z.1,Y k z)) ⁻¹' far X (scale k)
  let P := (μ : Measure X).prod (volume : Measure unitInterval)
  have hb (k) : P (bad k) ≤ err k := by
    unfold P bad
    rw [← Measure.map_apply (measurable_fst.prodMk (hY k)) far_meas,hJ]
    exact (hγ k).2.2
  have hs' : ∑' k, P (bad k) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum (f := fun k => P (bad k)) (g := err) hb)
    unfold err
    rw [ENNReal.tsum_geometric_two]
    norm_num
  have h0 : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ae_eventually_notMem hs'] with z hz
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  filter_upwards [hz,h0.eventually_lt_const hd] with k hk hkd
  rw [dist_comm]
  exact (lt_of_not_ge hk).trans hkd

end
end BLBC.Manuscript.Coupling
