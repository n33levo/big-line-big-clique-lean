import BLBC.Section8.Stabilization
import BLBC.Section8.Finite

/-! Page 19. Markov bounds and a summable error budget for the countable
unit cells give compact sets with finite counts on every bounded square.
Apply Prokhorov to these sets before choosing the coupling. -/
namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1700000


variable {m : ProbabilityMeasure Pt} {Q : Set Pt}

def boundedCounts (Q : Set Pt) (N : Grid → ℕ) : Set Process :=
  allowed Q ∩ ⋂ h, (occupied h (N h))ᶜ

lemma counts_compact (hc : IsCompact Q) (N : Grid → ℕ) : IsCompact (boundedCounts Q N) :=
  (allowed_compact hc).inter_right (isClosed_iInter fun h => (occupied_open h _).isClosed_compl)

lemma finite_counts (Q : Set Pt) (N : Grid → ℕ) :
    boundedCounts Q N ⊆ {ω | finiteLists ω} := by
  intro ω hω g
  exact ⟨N g,mem_iInter.mp hω.2 g⟩

lemma count_error (hm : (m : Measure Pt) = centers Q) (P : Finset Pt)
    (D : SimpleGraph Pt) (v : Pt → Pt) (h : Grid) {k : ℕ} (hk : 0 < k) :
    (law m P D v : Measure Process) (occupied h k) ≤ (volume Q)⁻¹ * (k:ℝ≥0∞)⁻¹ := by
  by_cases he : P = ∅
  · rw [law_map,Measure.map_apply (raw_meas _ _ _) (occupied_open _ _).measurableSet]
    have e : raw P D v ⁻¹' occupied h k = ∅ := by
      ext q
      simp [occupied_iff,cluster,hits,pairs,he]
    rw [e,measure_empty]
    exact zero_le
  exact occupied_bound hm (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)) D v h hk

theorem compact_counts (hm : (m : Measure Pt) = centers Q) (hc : IsCompact Q)
    (hq : ∀ᵐ q ∂(m : Measure Pt), q ∈ Q) (hv : 0 < volume Q) {ε : ℝ≥0} (he : 0 < ε) :
    ∃ N : Grid → ℕ, ∀ (P : Finset Pt) (D : SimpleGraph Pt) (v : Pt → Pt),
      law m P D v (boundedCounts Q N)ᶜ ≤ ε := by
  obtain ⟨δ,hδ,hsmall⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.coe_pos.mpr he).ne' Grid
  have hlim : Tendsto (fun k : ℕ => (volume Q)⁻¹ * (k:ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := (volume Q)⁻¹)
      ENNReal.tendsto_inv_nat_nhds_zero (.inr (ENNReal.inv_ne_top.mpr hv.ne'))
  choose N hN using fun h => ((eventually_gt_atTop 0).and
    (hlim.eventually_lt_const (hδ h))).exists
  refine ⟨N,fun P D v => ?_⟩
  let ν := law m P D v
  rw [← ENNReal.coe_le_coe,ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    boundedCounts,compl_inter,compl_iInter]
  simp only [compl_compl]
  have hh : (ν : Measure Process) (allowed Q)ᶜ = 0 :=
    (ProbabilityMeasure.null_iff_toMeasure_null _ _).mp (law_support hc hq _ _ _)
  refine (measure_union_le _ _).trans ?_
  rw [hh,zero_add]
  exact (measure_iUnion_le _).trans ((tsum_le_tsum fun h =>
    (count_error hm P D v h (hN h).1).trans (hN h).2.le).trans hsmall.le)

theorem prokhorov (hm : (m : Measure Pt) = centers Q) (hc : IsCompact Q)
    (hq : ∀ᵐ q ∂(m : Measure Pt), q ∈ Q) (hv : 0 < volume Q)
    (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (v : ℕ → Pt → Pt) :
    ∃ (π : ProbabilityMeasure Process) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => law m (A (φ n)) (D (φ n)) (v (φ n))) atTop (𝓝 π) ∧
      π.map Prod.fst = m ∧ ∀ᵐ ω ∂(π : Measure Process), finiteLists ω := by
  let _ := TopologicalSpace.metrizableSpaceMetric Process
  let u := fun n : ℕ => 1 / ((n:ℝ≥0)+1)
  have hu : Tendsto u atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    simpa [u] using (show Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) from
      tendsto_one_div_add_atTop_nhds_zero_nat)
  choose N hN using fun i => compact_counts hm hc hq hv (show 0 < u i by unfold u; positivity)
  have hk := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (K := fun i => boundedCounts Q (N i)) hu (fun _ => counts_compact hc _) (.inl inferInstance)
  obtain ⟨π,hπ,φ,hφ,ht⟩ := hk.tendsto_subseq (x := fun n => law m (A n) (D n) (v n))
    (fun n i => hN i _ _ _)
  have hpr := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht continuous_fst
  simp only [Function.comp_apply,law_center] at hpr
  refine ⟨π,φ,hφ,ht,tendsto_nhds_unique hpr tendsto_const_nhds,?_⟩
  change (π : Measure Process) {ω | finiteLists ω}ᶜ = 0
  apply le_bot_iff.mp
  have hu' := ENNReal.tendsto_coe.mpr hu
  rw [ENNReal.coe_zero] at hu'
  apply ge_of_tendsto' hu'
  intro i
  refine (measure_mono (compl_subset_compl.mpr (finite_counts Q (N i)))).trans ?_
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact ENNReal.coe_le_coe.mpr (hπ i)

end
end BLBC.Sweep.Local.AsWritten
