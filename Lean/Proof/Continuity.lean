import Proof.Balls
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Instances.Nat

/-! Pages 19–20. Vague convergence alone gives eventual equality of
integer counts on relatively compact sets with null limit boundary. -/
namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1700000



variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

lemma insert_test {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ F : X → ℝ, Continuous F ∧ HasCompactSupport F ∧
      ∀ μ : Measure X, IsLocallyFiniteMeasure μ →
        μ K ≤ ENNReal.ofReal (∫ x, F x ∂μ) ∧ ENNReal.ofReal (∫ x, F x ∂μ) ≤ μ U := by
  obtain ⟨F,h1,h0,hF,hb⟩ := exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
    (Set.disjoint_left.mpr fun x hx h' => h' (h hx))
  refine ⟨F,F.continuous,hF,fun μ hi => ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal (F.continuous.integrable_of_hasCompactSupport hF)
    (ae_of_all _ fun x => (hb x).1)]
  constructor
  · rw [← lintegral_indicator_one hK.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ K
    · simp [hx,h1 hx]
    simp [hx]
  rw [← lintegral_indicator_one hU.measurableSet]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ U
  · simpa [hx] using ENNReal.ofReal_le_ofReal (hb x).2
  simp [hx,h0 hx]

variable {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.Regular]
  {ν : ℕ → Measure X} [∀ i, IsLocallyFiniteMeasure (ν i)]

theorem vague_continuity_set
    (hv : ∀ F : X → ℝ, Continuous F → HasCompactSupport F →
      Tendsto (fun n => ∫ x, F x ∂ν n) atTop (𝓝 (∫ x, F x ∂μ)))
    {S : Set X} (hc : IsCompact (closure S)) (hb : μ (frontier S) = 0) :
    Tendsto (fun n => ν n S) atTop (𝓝 (μ S)) := by
  refine tendsto_measure_of_le_liminf_measure_of_limsup_measure_le
    interior_subset subset_closure hb ?_ ?_
  · by_contra! h
    obtain ⟨K,hK,hc',hgt⟩ := isOpen_interior.exists_lt_isCompact h
    obtain ⟨f,hf,hk,he⟩ := insert_test hc' isOpen_interior hK
    have ht := ENNReal.tendsto_ofReal (hv f hf hk)
    exact hgt.not_ge ((he μ inferInstance).1.trans
      (ht.liminf_eq.ge.trans (liminf_le_liminf (.of_forall fun i => (he (ν i) inferInstance).2))))
  · by_contra! h
    obtain ⟨U,hU,ho,hu⟩ := Set.exists_isOpen_lt_of_lt _ _ h
    obtain ⟨f,hf,hk,he⟩ := insert_test hc ho hU
    have ht := ENNReal.tendsto_ofReal (hv f hf hk)
    exact hu.not_ge ((limsup_le_limsup (.of_forall fun i =>
      (he (ν i) inferInstance).1)).trans (ht.limsup_eq.le.trans (he μ inferInstance).2))

lemma discrete_limit {a : ℕ → ℝ≥0∞} {b : ℝ≥0∞} (hb : b ≠ ∞)
    (ha : ∀ n, ∃ k : ℕ, a n = k) (ht : Tendsto a atTop (𝓝 b)) :
    (∃ k : ℕ, b = k) ∧ ∀ᶠ n in atTop, a n = b := by
  choose k hk using ha
  have ht' : Tendsto (fun n => (k n:ℝ)) atTop (𝓝 b.toReal) := by
    simpa [Function.comp_def,funext hk] using (ENNReal.tendsto_toReal hb).comp ht
  have he := Nat.isClosedEmbedding_coe_real
  obtain ⟨j,hj⟩ := he.isClosed_range.mem_of_tendsto ht'
    (.of_forall fun n => Set.mem_range_self (k n))
  have ej : b = (j:ℝ≥0∞) := by
    apply (ENNReal.toReal_eq_toReal_iff' hb (ENNReal.natCast_ne_top _)).mp
    rw [ENNReal.toReal_natCast,hj]
  rw [← hj] at ht'
  have hl : Tendsto k atTop (𝓝 j) := he.isEmbedding.tendsto_nhds_iff.mpr ht'
  rw [nhds_discrete,tendsto_pure] at hl
  exact ⟨⟨j,ej⟩,hl.mono fun n h => by rw [hk n,h,ej]⟩

/-- Relative compactness and a null boundary suffice for eventual equality.
The limiting measure need not have been given by a record list. -/
theorem integer_continuity_set
    (hv : ∀ F : X → ℝ, Continuous F → HasCompactSupport F →
      Tendsto (fun n => ∫ x, F x ∂ν n) atTop (𝓝 (∫ x, F x ∂μ)))
    {S : Set X} (hc : IsCompact (closure S)) (hb : μ (frontier S) = 0)
    (hm : ∀ n, ∃ k : ℕ, ν n S = k) :
    (∃ k : ℕ, μ S = k) ∧ ∀ᶠ n in atTop, ν n S = μ S :=
  discrete_limit (ne_top_of_le_ne_top hc.measure_lt_top.ne (measure_mono subset_closure))
    hm (vague_continuity_set hv hc hb)

theorem counting_limit {Y : Type} [MetricSpace Y] [ProperSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {ρ : Measure Y} [IsLocallyFiniteMeasure ρ]
    {m : ℕ → Measure Y} [∀ i, IsLocallyFiniteMeasure (m i)]
    (hv : ∀ F : Y → ℝ, Continuous F → HasCompactSupport F →
      Tendsto (fun n => ∫ x, F x ∂m n) atTop (𝓝 (∫ x, F x ∂ρ)))
    (hm : ∀ S : Set Y, IsCompact (closure S) → ∀ n, ∃ k : ℕ, m n S = k) :
    (∀ z ∈ ρ.support, ∃ n : ℕ, 0 < n ∧ ρ {z} = n) ∧
      (∀ s, IsCompact s → (ρ.support ∩ s).Finite) ∧
      (∀ S, IsCompact (closure S) → ρ (frontier S) = 0 → ∀ᶠ n in atTop, m n S = ρ S) := by
  have hc (S : Set Y) (hS : IsCompact (closure S)) (hb : ρ (frontier S) = 0) :=
    integer_continuity_set hv hS hb (hm S hS)
  have ha : ∀ z ∈ ρ.support, ∃ n : ℕ, 0 < n ∧ ρ {z} = n := by
    intro z hz
    refine shrink z hz fun r _ hb => ?_
    have hk : IsCompact (closure (Metric.ball z r)) :=
      (isCompact_closedBall z r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
    exact (hc _ hk hb).1
  exact ⟨ha,fun _ hk => finite_support ha hk,fun S hS hb => (hc S hS hb).2⟩

end
end BLBC.Sweep.Local.AsWritten
