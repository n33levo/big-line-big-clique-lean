import Paper.Multiplicity
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Pages 19–20. Pass integrality to balls with null boundary and
shrink around a support point. Local finiteness then bounds the number
of distinct support points in a compact set. -/
namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1200000


variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsLocallyFiniteMeasure μ] [SFinite μ] [μ.OuterRegular]

omit [IsLocallyFiniteMeasure μ] [μ.OuterRegular] in
lemma good_radius (μ : Measure X) [SFinite μ] (z : X) {δ : ℝ} (hd : 0 < δ) :
    ∃ r ∈ Ioo (0:ℝ) δ, μ (frontier (ball z r)) = 0 := by
  have h : Set.Countable {r : ℝ | 0 < μ (sphere z r)} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun _ => isClosed_sphere.measurableSet) (by
      intro a b hab
      exact Set.disjoint_left.mpr fun x h h' => hab ((mem_sphere.mp h).symm.trans (mem_sphere.mp h')))
  have hp : volume (Ioo (0:ℝ) δ) ≠ 0 := by
    rw [Real.volume_Ioo,sub_zero]
    exact (ENNReal.ofReal_pos.mpr hd).ne'
  obtain ⟨r,hr,he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp
    (ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (h.measure_zero volume)))
  exact ⟨r,hr,measure_mono_null frontier_ball_subset_sphere (nonpos_iff_eq_zero.mp (not_lt.mp he))⟩

omit [IsLocallyFiniteMeasure μ] in
lemma shrink (z : X) (hz : z ∈ μ.support)
    (hm : ∀ r : ℝ, 0 < r → μ (frontier (ball z r)) = 0 → ∃ n : ℕ, μ (ball z r) = n) :
    ∃ n : ℕ, 0 < n ∧ μ {z} = n := by
  let P := fun n : ℕ => ∃ r : ℝ, 0 < r ∧ μ (ball z r) = n
  have hP : ∃ n, P n := by
    obtain ⟨r,hr,h⟩ := good_radius μ z zero_lt_one
    obtain ⟨n,e⟩ := hm _ hr.1 h
    exact ⟨n,r,hr.1,e⟩
  let n := Nat.find hP
  obtain ⟨r,hr,he⟩ := Nat.find_spec hP
  have hp := (Measure.mem_support_iff_forall _).mp hz _ (ball_mem_nhds z hr)
  rw [he] at hp
  refine ⟨n,by exact_mod_cast hp,le_antisymm
    ((measure_mono (singleton_subset_iff.mpr (mem_ball_self hr))).trans he.le) ?_⟩
  by_contra! hlt
  obtain ⟨U,hu,ho,hU⟩ := Set.exists_isOpen_lt_of_lt _ _ hlt
  obtain ⟨δ,hd,hδ⟩ := Metric.isOpen_iff.mp ho z (singleton_subset_iff.mp hu)
  obtain ⟨t,ht,h⟩ := good_radius μ z hd
  obtain ⟨m,e⟩ := hm _ ht.1 h
  have hmn : (m:ℝ≥0∞) < n := e.symm.trans_lt
    ((measure_mono ((ball_subset_ball ht.2.le).trans hδ)).trans_lt hU)
  exact (Nat.find_min hP (show m < n by exact_mod_cast hmn)) ⟨t,ht.1,e⟩

omit [SFinite μ] [μ.OuterRegular] in
lemma finite_support (h : ∀ z ∈ μ.support, ∃ n : ℕ, 0 < n ∧ μ {z} = n)
    {S : Set X} (hs : IsCompact S) : (μ.support ∩ S).Finite := by
  by_contra hi
  obtain ⟨n,hn⟩ := exists_nat_gt (μ S).toReal
  obtain ⟨s,hsub,hsn⟩ := Set.Infinite.exists_subset_card_eq hi n
  have hd : Set.PairwiseDisjoint (s : Set X) (fun z => ({z} : Set X)) :=
    fun a _ b _ hab => by simpa using hab
  have hle : (s.card:ℝ≥0∞) ≤ μ S := calc
    _ = ∑ _z ∈ s, (1:ℝ≥0∞) := by simp
    _ ≤ ∑ z ∈ s, μ {z} := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨k,hk,e⟩ := h z (hsub hz).1
      rw [e]
      exact_mod_cast Nat.succ_le_of_lt hk
    _ = μ (⋃ z ∈ s, ({z} : Set X)) :=
      (measure_biUnion_finset hd (fun _ _ => measurableSet_singleton _)).symm
    _ ≤ _ := measure_mono (iUnion₂_subset fun z hz => singleton_subset_iff.mpr (hsub hz).2)
  rw [hsn] at hle
  exact hn.not_ge (by simpa using ENNReal.toReal_mono hs.measure_lt_top.ne hle)


variable {ω : Process} {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt}
    {v : ℕ → Pt → Pt} {q : ℕ → Pt}

theorem shrinking_balls (hw : validLists ω)
    (ht : Tendsto (fun n => raw (A n) (D n) (v n) (q n)) atTop (𝓝 ω)) :
    (∀ z ∈ (counting ω).support, ∃ n : ℕ, 0 < n ∧ counting ω {z} = n) ∧
    ∀ s, IsCompact s → ((counting ω).support ∩ s).Finite := by
  let _ := TopologicalSpace.metrizableSpaceMetric Details
  have := counting_locally_finite hw
  suffices h : ∀ z ∈ (counting ω).support, ∃ n : ℕ, 0 < n ∧ counting ω {z} = n from
    ⟨h,fun _ hs => finite_support h hs⟩
  intro z hz
  apply shrink z hz
  intro r _ hb
  have hs : ball z r ⊆ spatial (r+‖z.1‖) := by
    intro x hx
    have h := (show dist x.1 z.1 ≤ dist x z from le_max_left _ _).trans (mem_ball.mp hx).le
    rw [dist_eq_norm] at h
    exact (norm_le_norm_sub_add x.1 z.1).trans (add_le_add_left h _)
  obtain ⟨n,hn⟩ := (Paper.continuity_count ht hw hs hb).exists
  rw [← hn]
  exact Paper.integer_mass (valid_raw _ _ _ _) hs

end
end BLBC.Sweep.Local.AsWritten
