import BLBC.Section7.Vertices

/-!
# Ordered marked pairs and the varying strict prefix

The abscissa diagonal has zero mass even if the joint velocity law
has atoms. Thus the whole distribution of ordered pairs has a weak
limit before restriction to the interior parameter region.
-/
namespace BLBC.Sweep.Second
open MeasureTheory Filter Topology Set Finset BoundedContinuousFunction
noncomputable section

variable {A : ℕ → Finset Pt} {w : ℕ → Pt → Pt} {ξ : Measure ℝ}
  {ν : ProbabilityMeasure Pt} {μ : ProbabilityMeasure Label}

lemma prob_sfinite {α : Type} [MeasurableSpace α] (m : Measure α) [IsProbabilityMeasure m] :
    SFinite m := by infer_instance

lemma distinct_ae [NullSingletonClass ξ] (hf : (μ : Measure Label).fst = ξ.prod unitVolume) :
    ∀ᵐ e ∂((μ.prod μ : ProbabilityMeasure Endpoints) : Measure Endpoints), e.1.1.1 ≠ e.2.1.1 := by
  have hx : (μ : Measure Label).map (fun z => z.1.1) = ξ := by
    change ((μ : Measure Label).map (Prod.fst ∘ Prod.fst)) = ξ
    rw [← Measure.map_map measurable_fst measurable_fst]
    change (μ : Measure Label).fst.fst = ξ
    rw [hf,Measure.fst_prod]
  rw [ProbabilityMeasure.toMeasure_prod]
  let : SFinite (μ : Measure Label) := prob_sfinite _
  have hm : MeasurableSet {e : Endpoints | e.1.1.1 = e.2.1.1} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  exact (Measure.ae_prod_iff_ae_ae (μ := (μ : Measure Label)) (ν := (μ : Measure Label))
    (p := fun e => e.1.1.1 ≠ e.2.1.1) hm.compl).mpr (by
    filter_upwards with z
    apply ae_of_ae_map (f := fun t : Label => t.1.1) (p := fun x => z.1.1 ≠ x)
      (by fun_prop)
    rw [hx]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := ξ) z.1.1)]
      with x h using fun he => h he.symm)

def ordered (f : Endpoints → PairData) (F : PairData →ᵇ ℝ) (e : Endpoints) : ℝ :=
  if e.1.1.1 < e.2.1.1 then F (f e) else 0

lemma ordered_meas {f : Endpoints → PairData} (hf : Measurable f) (F : PairData →ᵇ ℝ) :
    Measurable (ordered f F) :=
  Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
    (F.continuous.measurable.comp hf) measurable_const

lemma ordered_bound (f : Endpoints → PairData) (F : PairData →ᵇ ℝ) (e : Endpoints) :
    ‖ordered f F e‖ ≤ ‖F‖ := by
  unfold ordered
  split
  · exact F.norm_coe_le_norm _
  · simp

def clamp (r : ℝ) (hr : 0 ≤ r) : ℝ →ᵇ ℝ :=
  ofNormedAddCommGroup (fun x => min (max x (-r)) r) (by fun_prop) r fun x => by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_min (le_max_right _ _) (by linarith),min_le_right _ _⟩

lemma clamp_ordered (f : Endpoints → PairData) (F : PairData →ᵇ ℝ) (e : Endpoints) :
    clamp ‖F‖ (norm_nonneg _) (ordered f F e) = ordered f F e := by
  have h := ordered_bound f F e
  rw [Real.norm_eq_abs,abs_le] at h
  exact (congrArg (min · ‖F‖) (max_eq_left h.1)).trans (min_eq_left h.2)

set_option maxHeartbeats 900000 in
lemma ordered_limit [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (he : (ν : Measure Pt) = ξ.prod unitVolume) (hf : (μ : Measure Label).fst = ξ.prod unitVolume)
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (hn : Tendsto (fun n => (A n).card) atTop atTop)
    (ha : Tendsto (fun n => empirical (A n) id) atTop (𝓝 ν))
    (hw : Tendsto (fun n => joint (A n) (w n)) atTop (𝓝 μ)) (F : PairData →ᵇ ℝ) :
    Tendsto (fun n => ∫ e, ordered (finiteData (A n)) F e
      ∂((joint (A n) (w n)).prod (joint (A n) (w n)) : Measure Endpoints)) atTop
      (𝓝 (∫ e, ordered (limitData ξ) F e ∂(μ.prod μ : Measure Endpoints))) := by
  have hl : ∀ᵐ e ∂(μ.prod μ : Measure Endpoints),
      Tendsto (fun b : ℕ × Endpoints => ordered (finiteData (A b.1)) F b.2)
        (atTop ×ˢ 𝓝 e) (𝓝 (ordered (limitData ξ) F e)) := by
    filter_upwards [distinct_ae hf] with e h
    have ht : Tendsto (fun b : ℕ × Endpoints => b.2) (atTop ×ˢ 𝓝 e) (𝓝 e) := tendsto_snd
    have h₁ := ht.fst_nhds.fst_nhds.fst_nhds
    have h₂ := ht.snd_nhds.fst_nhds.fst_nhds
    rcases lt_or_gt_of_ne h with h'|h'
    · rw [ordered,ite_eq_left h']
      refine ((F.continuous.tendsto _).comp (data_limit he hξ hn ha h)).congr' ?_
      filter_upwards [h₁.eventually_lt h₂ h'] with b hb
      exact (ite_eq_left hb).symm
    · rw [ordered,ite_eq_right h'.not_gt]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h₂.eventually_lt h₁ h'] with b hb
      exact (ite_eq_right hb.not_gt).symm
  have hv := varying_integral (product_limit hw) (fun n => ordered_meas (finiteData_meas (A n)) F)
    (ordered_meas limitData_meas F) hl (clamp ‖F‖ (norm_nonneg _))
  simpa only [clamp_ordered] using hv

end
end BLBC.Sweep.Second
