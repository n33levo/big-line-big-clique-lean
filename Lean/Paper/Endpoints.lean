import BLBC.Section9.Projection
import BLBC.Section9.ComponentLine

/-! Page 28. The endpoint law with both multiplicities and its abscissa
density. The mark map is evaluated on the conull set of ordinary marks. -/
namespace BLBC.Sweep.Layers.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 750000
open Local Second
variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {ω : Process} {φ : ℕ → ℕ} {ν : Measure Details} [IsFiniteMeasure ν]
  {l r : ℝ}

def endpointLaw (ν : Measure Details) : Measure EndMark :=
  ν.map (unpack ∘ Prod.fst) + ν.map (unpack ∘ fun d : Details => d.2.1)

instance (ν : Measure Details) [IsFiniteMeasure ν] : IsFiniteMeasure (endpointLaw ν) := by
  unfold endpointLaw
  infer_instance

omit [IsFiniteMeasure ν] in
lemma endpoints_ae {p : EndMark → Prop} (hp : MeasurableSet {z | p z}) :
    (∀ᵐ z ∂endpointLaw ν, p z) ↔
      ∀ᵐ d ∂ν, p (unpack d.1) ∧ p (unpack d.2.1) := by
  rw [endpointLaw,ae_add_measure_iff,ae_map_iff (unpack_meas.comp measurable_fst).aemeasurable hp,
    ae_map_iff (unpack_meas.comp measurable_snd.fst).aemeasurable hp]
  exact ⟨fun h => h.1.and h.2, fun h => ⟨h.mono fun _ a => a.1,h.mono fun _ a => a.2⟩⟩

def density (ξ : Measure ℝ) (x : ℝ) :=
  intensityScale ξ * ∫⁻ y, ENNReal.ofReal |y-x| ∂ξ

lemma density_meas (ξ : Measure ℝ) [IsProbabilityMeasure ξ] : Measurable (density ξ) := by
  have h : Measurable (fun z : Pt => ENNReal.ofReal |z.2-z.1|) := by fun_prop
  exact measurable_const.mul h.lintegral_prod_right

lemma away (ξ : Measure ℝ) [NullSingletonClass ξ] (x : ℝ) : ∀ᵐ y ∂ξ, y ≠ x :=
  measure_eq_zero_iff_ae_notMem.mp (measure_singleton x)

lemma density_pos (hξ : ∀ᵐ t ∂ξ, t ∈ Icc (0:ℝ) 1) (x : ℝ) : 0 < density ξ x := by
  refine pos_iff_ne_zero.mpr (mul_ne_zero
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (det_pos hξ))).ne' ?_)
  apply ne_of_gt
  have hm : Measurable (fun y : ℝ => ENNReal.ofReal |y-x|) := by fun_prop
  by_contra! h
  have he := (lintegral_eq_zero_iff hm).mp (le_antisymm h bot_le)
  obtain ⟨y,hy,hn⟩ := (he.and (away ξ x)).exists
  exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hn))).ne' hy

lemma gap_sum (p : Pt) :
    positiveGap p + positiveGap p.swap = ENNReal.ofReal |p.2-p.1| := by
  rcases le_total p.1 p.2 with h|h
  · simp [positiveGap,abs_of_nonneg (sub_nonneg.mpr h),
      ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr h)]
  · simp [positiveGap,abs_of_nonpos (sub_nonpos.mpr h),
      ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr h)]

omit [NullSingletonClass ξ] [IsFiniteMeasure ν] in
lemma endpoint_density (hp : pairCount ν = gapProduct ξ (intensityScale ξ)) :
    (endpointLaw ν).map Prod.fst = ξ.withDensity (density ξ) := by
  ext S hs
  have e : ((endpointLaw ν).map Prod.fst) S =
      pairCount ν (Prod.fst ⁻¹' S) + pairCount ν (Prod.snd ⁻¹' S) := by
    rw [Measure.map_apply measurable_fst hs,endpointLaw,add_apply,
      Measure.map_apply (unpack_meas.comp measurable_fst) (measurable_fst hs),
      Measure.map_apply (unpack_meas.comp measurable_snd.fst) (measurable_fst hs),
      pairCount,Measure.map_apply pairAbscissas_cont.measurable (measurable_fst hs),
      Measure.map_apply pairAbscissas_cont.measurable (measurable_snd hs)]
    rfl
  let g := (Prod.fst ⁻¹' S : Set Pt).indicator positiveGap
  let h := (Prod.snd ⁻¹' S : Set Pt).indicator positiveGap
  have hg : Measurable g := positiveGap_meas.indicator (measurable_fst hs)
  rw [e,hp,gapProduct,withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ (measurable_snd hs),withDensity_apply _ hs,
    ← lintegral_indicator (measurable_fst hs),← lintegral_indicator (measurable_snd hs),
    lintegral_smul_measure,lintegral_smul_measure,smul_eq_mul,smul_eq_mul,← mul_add]
  change intensityScale ξ * ((∫⁻ p, g p ∂ξ.prod ξ) + ∫⁻ p, h p ∂ξ.prod ξ) = _
  rw [← lintegral_prod_swap h,← lintegral_add_left hg]
  have hh : Measurable h := positiveGap_meas.indicator (measurable_snd hs)
  have hgh : Measurable (fun p : Pt => g p + h p.swap) :=
    hg.add (hh.comp measurable_swap)
  have hI : Measurable (fun x : ℝ => ∫⁻ y, g (x,y) + h (x,y).swap ∂ξ) := hgh.lintegral_prod_right
  rw [lintegral_prod _ hgh.aemeasurable,← lintegral_indicator hs,
    ← lintegral_const_mul _ hI]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx,density]
    congr 1
    apply lintegral_congr
    intro y
    simpa [g,h,hx] using gap_sum (x,y)
  · simp [g,h,hx]

omit [IsFiniteMeasure ν] in
lemma same_null (hξ : ∀ᵐ t ∂ξ, t ∈ Icc (0:ℝ) 1)
    (hp : pairCount ν = gapProduct ξ (intensityScale ξ)) {p : ℝ → Prop}
    (hm : MeasurableSet {x | p x}) :
    (∀ᵐ x ∂ξ, p x) ↔ ∀ᵐ z ∂endpointLaw ν, p z.1 := by
  rw [← ae_map_iff (μ := endpointLaw ν) measurable_fst.aemeasurable hm,endpoint_density hp,
    ae_withDensity_iff (density_meas ξ)]
  exact ⟨fun h => h.mono fun _ hx _ => hx,
    fun h => h.mono fun x hx => hx (density_pos hξ x).ne'⟩

omit [IsFiniteMeasure ν] in
lemma linear_zero (hξ : ∀ᵐ t ∂ξ, t ∈ Icc (0:ℝ) 1)
    (hp : pairCount ν = gapProduct ξ (intensityScale ξ)) (hr : 0 < ξ (Ioo l r))
    {s t : ℝ} (h : ∀ᵐ z ∂endpointLaw ν, z.1 ∈ Ioo l r → s + t*z.1 = 0) :
    s = 0 ∧ t = 0 := by
  have hm : MeasurableSet {x : ℝ | x ∈ Ioo l r → s + t*x = 0} := by
    simp only [imp_iff_not_or, Set.ofPred_or]
    exact measurableSet_Ioo.compl.union (measurableSet_eq_fun (by fun_prop) measurable_const)
  have he := (same_null hξ hp hm).mpr h
  have ho : ∀ᵐ x ∂ξ.restrict (Ioo l r), s + t*x = 0 := (ae_restrict_iff' measurableSet_Ioo).mpr he
  have : NeZero (ξ.restrict (Ioo l r)) := ⟨fun he => hr.ne' (by
    have h0 := congrArg (fun μ : Measure ℝ => μ univ) he
    simpa [Measure.restrict_apply MeasurableSet.univ] using h0)⟩
  obtain ⟨x,hx⟩ := ho.exists
  obtain ⟨y,hy,hne⟩ := (ho.and (away _ x)).exists
  have ht : t = 0 := (mul_eq_zero.mp (show t*(y-x) = 0 by linarith)).resolve_right
    (sub_ne_zero.mpr hne)
  exact ⟨by simpa [ht] using hx,ht⟩

end
end BLBC.Sweep.Layers.Paper
