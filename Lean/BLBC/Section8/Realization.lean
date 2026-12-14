import BLBC.Section8.Process

/-!
# Realizing individual support points by finite configurations

The geometric arguments only need an approximating sequence for
almost every outcome. Portmanteau produces actual sampled centers
for each support point. The indices may depend on the outcome.
Statements about expectations use weak convergence separately.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}

theorem realize (hm : ∀ᵐ q ∂(m : Measure Pt), q ∈ Q)
    (ht : Tendsto (fun j => law m (A j) (D j) (v j)) atTop (𝓝 π))
    {ω : Process} (hω : ω ∈ (π : Measure Process).support) :
    ∃ (j : ℕ → ℕ) (q : ℕ → Pt), Tendsto j atTop atTop ∧ (∀ n, q n ∈ Q) ∧
      Tendsto (fun n => raw (A (j n)) (D (j n)) (v (j n)) (q n)) atTop (𝓝 ω) := by
  let _ := TopologicalSpace.metrizableSpaceMetric Process
  let d := fun n : ℕ => 1/(n+1:ℝ)
  have hd (n) : 0 < d n := by unfold d; positivity
  have hl : Tendsto d atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)
  have he (n : ℕ) : ∃ j ≥ n, ∃ q ∈ Q, raw (A j) (D j) (v j) q ∈ ball ω (d n) := by
    have hp := (Measure.mem_support_iff_forall ω).mp hω _ (ball_mem_nhds _ (hd n))
    have hpos := hp.trans_le
      (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht isOpen_ball)
    obtain ⟨j,hj,hh⟩ := ((eventually_ge_atTop n).and (eventually_lt_of_lt_liminf hpos)).exists
    rw [law_map,Measure.map_apply (raw_meas _ _ _) isOpen_ball.measurableSet] at hh
    refine ⟨j,hj,?_⟩
    by_contra! h
    exact hh.ne' (measure_eq_zero_iff_ae_notMem.mpr (hm.mono fun q hq => h q hq))
  choose j hj q hq h using he
  refine ⟨j,q,tendsto_atTop_mono hj tendsto_id,hq,Metric.tendsto_nhds.mpr ?_⟩
  intro δ hδ
  filter_upwards [hl.eventually_lt_const hδ] with n hn
  exact (mem_ball.mp (h n)).trans hn

theorem support_realization (hc : IsCompact Q) (hv : 0 < volume Q)
    (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt) (v : ℕ → Pt → Pt) :
    ∃ (m : ProbabilityMeasure Pt) (π : ProbabilityMeasure Process) (φ : ℕ → ℕ),
      (m : Measure Pt) = centers Q ∧ StrictMono φ ∧
      Tendsto (fun n => law m (A (φ n)) (D (φ n)) (v (φ n))) atTop (𝓝 π) ∧
      π.map Prod.fst = m ∧
      ∀ᵐ ω ∂(π : Measure Process), ω.1 ∈ Q ∧
        ∃ (j : ℕ → ℕ) (q : ℕ → Pt), Tendsto j atTop atTop ∧ (∀ n, q n ∈ Q) ∧
          Tendsto (fun n => raw (A (φ (j n))) (D (φ (j n))) (v (φ (j n))) (q n)) atTop (𝓝 ω) := by
  let m : ProbabilityMeasure Pt := ⟨centers Q,centers_prob hc hv⟩
  have hm : ∀ᵐ q ∂(m : Measure Pt), q ∈ Q := centers_mem hc
  obtain ⟨π,φ,hφ,ht,he⟩ := joint_subseq hc hm A D v
  refine ⟨m,π,φ,rfl,hφ,ht,he,?_⟩
  have hq : ∀ᵐ ω ∂(π : Measure Process), ω.1 ∈ Q := by
    apply ae_of_ae_map (p := fun q => q ∈ Q) measurable_fst.aemeasurable
    rw [← ProbabilityMeasure.toMeasure_map,he]
    exact hm
  filter_upwards [hq,Measure.support_mem_ae] with ω h hω
  exact ⟨h,realize (A := A ∘ φ) (D := D ∘ φ) (v := v ∘ φ) hm ht hω⟩

end
end BLBC.Sweep.Local
