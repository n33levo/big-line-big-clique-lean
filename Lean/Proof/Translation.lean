import Paper.TranslationRate
import BLBC.Section8.Stationarity
import Manuscript.Stationary

/-! Section 10.2. Apply the event bound to each finite observation,
which may vary with n. Then use the disappearance of the centre shift. -/
namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Second
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1200000


open BLBC.Sweep.Local.Manuscript
variable {m : ProbabilityMeasure Pt} {Q : Set Pt} {A : ℕ → Finset Pt}
  {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt} {π : ProbabilityMeasure Process}

theorem translated_limit {E : Type} [MeasurableSpace E] [TopologicalSpace E]
    [BorelSpace E] [TopologicalSpace.MetrizableSpace E] {ν : ProbabilityMeasure E}
    {F : ℕ → Pt → E} {N : ℕ → ℕ}
    (hm : (m : Measure Pt) = centers Q) (hc : IsCompact Q) (hv : 0 < volume Q)
    (hQ : Convex ℝ Q) (hn : Tendsto N atTop atTop) (h : Pt)
    (hf : ∀ n, Measurable (F n)) (ht : Tendsto (fun n => m.map (F n)) atTop (𝓝 ν)) :
    Tendsto (fun n => m.map ((F n) ∘ translated ((N n:ℝ)⁻¹ • h))) atTop (𝓝 ν) := by
  obtain ⟨C,_,hC⟩ := Paper.event_bound hc hv hQ h
  let e := fun n => if 0 < N n then ENNReal.ofReal (C / N n) else 1
  have he : Tendsto e atTop (𝓝 0) := by
    have h₀ : Tendsto (fun n => C / (N n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
    rw [← ENNReal.ofReal_zero]
    apply (ENNReal.tendsto_ofReal h₀).congr'
    exact (hn.eventually (eventually_gt_atTop 0)).mono fun _ hp => (ite_eq_left hp).symm
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro U hU
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hU).trans
    (perturb_liminf he ?_)
  intro n
  by_cases hp : 0 < N n
  · rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (hf n) hU.measurableSet,
      Measure.map_apply ((hf n).comp (translated _).continuous.measurable) hU.measurableSet,hm]
    let S := (F n) ⁻¹' U
    let T := (fun q => atOffset (N n) q h) ⁻¹' S
    have := centers_prob hc hv
    have hle : (centers Q).real S ≤ (centers Q).real T + C / N n :=
      by linarith [(abs_le.mp (hC (N n) hp S ((hf n) hU.measurableSet))).2]
    change centers Q S ≤ centers Q T + e n
    rw [show e n = _ from ite_eq_left hp,← ENNReal.ofReal_toReal (measure_ne_top (centers Q) S),
      ← ENNReal.ofReal_toReal (measure_ne_top (centers Q) T)]
    exact (ENNReal.ofReal_le_ofReal hle).trans ENNReal.ofReal_add_le
  · unfold e
    rw [ite_eq_right hp]
    exact (prob_le_one).trans le_add_self

theorem stationary (hm : (m : Measure Pt) = centers Q) (hc : IsCompact Q) (hv : 0 < volume Q) (hQ : Convex ℝ Q)
    (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (ht : Tendsto (fun n => law m (A n) (D n) (v n)) atTop (𝓝 π)) (g : Grid) :
    MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process) := by
  let _ := TopologicalSpace.metrizableSpaceMetric Process
  have h₁ := Second.varying_map ht (fun n => (move_cont (A n).card g).measurable)
    (shift_cont g).measurable (.of_forall (move_limit hn g))
  have h₂ := AsWritten.translated_limit hm hc hv hQ hn (vector g)
    (fun n => raw_meas (A n) (D n) (v n)) ht
  have he : π.map (shift g) = π := by
    refine tendsto_nhds_unique (h₁.congr' ?_) h₂
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n h
    exact law_move m h (D n) (v n) g
  exact ⟨(shift_cont g).measurable,congrArg (fun μ : ProbabilityMeasure Process =>
    (μ : Measure Process)) he⟩

theorem real_stationarity (hm : (m : Measure Pt) = centers Q) (hc : IsCompact Q)
    (hv : 0 < volume Q) (hQ : Convex ℝ Q) (hn : Tendsto (fun n => (A n).card) atTop atTop)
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
  have hf : ∀ᵐ ω ∂(π : Measure Process), finiteLists ω :=
    hvalid.mono fun ω h g => ⟨size ω g,fun he => (lt_irrefl _) ((h g _).mp he)⟩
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
  have h₂ := AsWritten.translated_limit hm hc hv hQ hn h hg hb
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
end BLBC.Sweep.Local.AsWritten
