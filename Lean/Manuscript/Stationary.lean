import Manuscript.Observers
/-! §10.2. For every real translation the full joint law of all marked
observations and recentered potentials is invariant, with centre fixed.
Finite observations are included by extending any list by zero. -/
namespace BLBC.Sweep.Local.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 950000

variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}


def readProcess (F : ℕ → ProbeTest) (h : Pt) (ω : Process) : Observation :=
  (ω.1,moved h ω.2.2,fun i => ∫ z, (F i).f (z.1-h,z.2) ∂counting ω)

lemma read_eq {ω : Process} (hw : validLists ω) (F : ℕ → ProbeTest) (h : Pt) :
    readProcess F h ω = tests F h 0 ω := by
  unfold readProcess tests
  simp only [add_zero,evaluate_eq _ hw]
  rfl

theorem real_stationarity (hm : (m : Measure Pt) = centers Q) (hc : IsCompact Q)
    (hv : 0 < volume Q) (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (hs : ∀ n, ∀ p ∈ A n, p ∈ square)
    (ht : Tendsto (fun n => law m (A n) (D n) (v n)) atTop (𝓝 π))
    (hvalid : ∀ᵐ ω ∂(π : Measure Process), validLists ω)
    (F : ℕ → ProbeTest) (h : Pt) :
    AEMeasurable (readProcess F h) (π : Measure Process) ∧
    (π : Measure Process).map (readProcess F h) = (π : Measure Process).map (readProcess F 0) := by
  let _ := TopologicalSpace.metrizableSpaceMetric Process
  let _ := TopologicalSpace.metrizableSpaceMetric Observation
  have he (a : Pt) : readProcess F a =ᵐ[(π : Measure Process)] tests F a 0 :=
    hvalid.mono fun _ hw => read_eq hw F a
  refine ⟨(tests_meas F h 0).aemeasurable.congr (he h).symm,?_⟩
  rw [Measure.map_congr (he h),Measure.map_congr (he 0)]
  let δ := fun n => ((A n).card:ℝ)⁻¹ • h
  have hd : Tendsto δ atTop (𝓝 0) := by
    have hl : Tendsto (fun n => ((A n).card:ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp hn).inv_tendsto_atTop
    simpa only [zero_smul] using hl.smul (tendsto_const_nhds (x := h))
  have hf := finite_ae hm hv hn ht
  have h₁ := Second.varying_map ht (fun n => tests_meas F h (δ n))
    (tests_meas F h 0) (hf.mono fun _ hω => tests_tendsto F h hd hω)
  have h₀ := Second.varying_map ht (fun _ => tests_meas F 0 0)
    (tests_meas F 0 0) (hf.mono fun _ hω => tests_tendsto F 0
      (δ := fun _ => 0) tendsto_const_nhds hω)
  let G := fun n => tests F 0 0 ∘ raw (A n) (D n) (v n)
  have hg (n) : Measurable (G n) := (tests_meas _ _ _).comp (raw_meas _ _ _)
  have hb : Tendsto (fun n => m.map (G n)) atTop (𝓝 (π.map (tests F 0 0))) := by
    refine h₀.congr' (.of_forall fun n => ?_)
    apply Subtype.ext
    change (law m (A n) (D n) (v n) : Measure Process).map (tests F 0 0) = _
    rw [law_map,Measure.map_map (tests_meas _ _ _) (raw_meas _ _ _)]
    rfl
  have h₂ := translated_limit hm hc hv hd hg hb
  have eq : π.map (tests F h 0) = π.map (tests F 0 0) := by
    refine tendsto_nhds_unique (h₁.congr' ?_) h₂
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n ha
    apply Subtype.ext
    change (law m (A n) (D n) (v n) : Measure Process).map (tests F h (δ n)) =
      (m : Measure Pt).map (G n ∘ translated (δ n))
    rw [law_map,Measure.map_map (tests_meas _ _ _) (raw_meas _ _ _)]
    exact congrArg (Measure.map · (m : Measure Pt)) (funext (tests_raw F h ha (hs n) _ _))
  exact congrArg (fun ν : ProbabilityMeasure Observation => (ν : Measure Observation)) eq

end
end BLBC.Sweep.Local.Manuscript
