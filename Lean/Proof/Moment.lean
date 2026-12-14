import Proof.Recover
import Proof.Gaps
import Proof.Continuous
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Page 24. The constant test and the continuous centred square.
All statements about conditional means are tested on every centre event. -/
namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Second
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1200000


open ProbabilityTheory BoundedContinuousFunction
variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ] {Q : Set Pt} {π : ProbabilityMeasure Process}

lemma symmetric_of_identified {P : Measure Pt} (h : Identified P) :
    symmetric P = intensityScale (recover P) • (recover P).prod (recover P) := by
  obtain ⟨hμ,hd,_,e⟩ := h
  exact (congrArg symmetric e).trans (symmetric_gap _ _)

def weightOf (P : Measure Pt) := (detA (recover P))⁻¹

lemma constant_test (hc : IsCompact Q) (hv : 0 < volume Q)
    (ha : Local.average π = target Q (pairLaw ξ κ))
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1)
    (hi : ∀ᵐ ω ∂(π : Measure Process), Identified (componentPairs π ω)) :
    Integrable (fun ω => weightOf (componentPairs π ω)) (π : Measure Process) ∧
      (∫ ω, weightOf (componentPairs π ω) ∂(π : Measure Process)) = (detA ξ)⁻¹ := by
  have := centers_prob hc hv
  have he := equation_11_6 hc.measurableSet ha hξ MeasurableSet.univ
  rw [preimage_univ,Measure.restrict_univ,measure_univ,one_smul] at he
  let Y := fun ω => symmetric (componentPairs π ω)
  have hm : Measurable Y := symmetric_meas.comp (componentPairs_meas π)
  have : IsFiniteMeasure ((π : Measure Process).bind Y) := by
    change IsFiniteMeasure ((π : Measure Process).bind (fun ω => symmetric (componentPairs π ω)))
    rw [he,intensityScale]
    constructor
    rw [smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact ENNReal.ofReal_lt_top
  have hmass (m : Measure ℝ) [IsProbabilityMeasure m] [NullSingletonClass m]
      (hx : ∀ᵐ t ∂m, t ∈ Icc (0:ℝ) 1) :
      (intensityScale m • m.prod m).real Set.univ = (detA m)⁻¹ := by
    rw [Measure.real_def,smul_apply,smul_eq_mul,measure_univ,mul_one,intensityScale,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (det_pos hx).le)]
  have hweight : (fun ω => (Y ω).real Set.univ) =ᵐ[(π : Measure Process)]
      fun ω => weightOf (componentPairs π ω) := by
    filter_upwards [hi] with ω h
    have e := symmetric_of_identified h
    obtain ⟨hμ,hd,hx,_⟩ := h
    rw [show Y ω = _ from e]
    exact hmass _ hx
  obtain ⟨hf,ht⟩ := real_bind (π := (π : Measure Process)) hm MeasurableSet.univ
  exact ⟨hf.congr hweight, (integral_congr_ae hweight.symm).trans (ht.trans
    ((congrArg (fun m : Measure Pt => m.real Set.univ) he).trans (hmass _ hξ)))⟩

def deviation (ξ : Measure ℝ) (f : ℝ → ℝ) (P : Measure Pt) :=
  weightOf P * ((∫ x, f x ∂recover P) - ∫ x, f x ∂ξ)^2

lemma first_moment (π : ProbabilityMeasure Process)
    (hi : ∀ᵐ ω ∂(π : Measure Process), Identified (componentPairs π ω))
    {f : ℝ → ℝ} (hf : Continuous f) :
    AEStronglyMeasurable (fun ω => ∫ x, f x ∂recover (componentPairs π ω))
      (π : Measure Process) := by
  have hm := (invariant_m π).mono (Spatial.invariant_le shift) le_rfl
  have hp := ((Measure.measurable_lintegral hf.measurable.ennreal_ofReal).comp hm).ennreal_toReal
  have hn := ((Measure.measurable_lintegral
    (show Measurable (fun x => -f x) from hf.measurable.neg).ennreal_ofReal).comp hm).ennreal_toReal
  apply (hp.sub hn).aestronglyMeasurable.congr
  filter_upwards [hi] with ω h
  obtain ⟨hμ,_,hx,_⟩ := h
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_on_unit hx hf)).symm

lemma integrable_deviation (hc : IsCompact Q) (hv : 0 < volume Q)
    (ha : Local.average π = target Q (pairLaw ξ κ))
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1)
    (hi : ∀ᵐ ω ∂(π : Measure Process), Identified (componentPairs π ω))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun ω => deviation ξ f (componentPairs π ω)) (π : Measure Process) := by
  have hw := (constant_test hc hv ha hξ hi).1
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  have hb (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) :
      ‖∫ x, f x ∂μ‖ ≤ C := by
    simpa [probReal_univ] using norm_integral_le_of_norm_le_const
      (μ := μ) (f := f) (C := C) (h.mono fun x hx => hC x hx)
  have hμ := first_moment π hi hf
  apply (hw.mul_const ((2*C)^2)).mono'
    (hw.aestronglyMeasurable.mul ((hμ.sub aestronglyMeasurable_const).pow 2))
  filter_upwards [hi] with ω h
  obtain ⟨hm,hd,hx,_⟩ := h
  have hp : 0 ≤ weightOf (componentPairs π ω) := inv_nonneg.mpr (det_pos hx).le
  change ‖deviation ξ f (componentPairs π ω)‖ ≤ weightOf (componentPairs π ω) * ((2*C)^2)
  rw [deviation,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp (sq_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ hp
  have hle := (norm_sub_le _ _).trans (add_le_add (hb _ hx) (hb _ hξ))
  rw [← two_mul,Real.norm_eq_abs] at hle
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2

theorem conditional_square (hc : IsCompact Q) (hv : 0 < volume Q)
    (ha : Local.average π = target Q (pairLaw ξ κ))
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1)
    (hi : ∀ᵐ ω ∂(π : Measure Process), Identified (componentPairs π ω))
    {f : ℝ → ℝ} (hf : Continuous f) {S : Set Pt} (hs : MeasurableSet S) :
    Integrable (fun ω => deviation ξ f (componentPairs π ω))
      ((π : Measure Process).restrict (Prod.fst ⁻¹' S)) ∧
    (∫ ω in Prod.fst ⁻¹' S, deviation ξ f (componentPairs π ω) ∂(π : Measure Process)) = 0 := by
  have := centers_prob hc hv
  let Y := fun ω => symmetric (componentPairs π ω)
  let ν := (π : Measure Process).restrict (Prod.fst ⁻¹' S)
  have hm : Measurable Y := symmetric_meas.comp (componentPairs_meas π)
  have he := equation_11_6 hc.measurableSet ha hξ hs
  rw [smul_smul] at he
  have hr : ∀ᵐ ω ∂ν, Identified (componentPairs π ω) := ae_restrict_of_ae hi
  obtain ⟨_,hk⟩ := continuous_square hm
    (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top) hξ he
    (hr.mono fun ω h => ⟨_,_,h.1,h.2.2.1,ENNReal.ofReal_ne_top,symmetric_of_identified h⟩) hf
  have hdev : (fun ω => ∫ p, tensor (centeredTest ξ f) p ∂Y ω) =ᵐ[ν]
      fun ω => deviation ξ f (componentPairs π ω) := by
    filter_upwards [hr] with ω h
    have e := symmetric_of_identified h
    obtain ⟨hμ,hd,hx,_⟩ := h
    rw [show Y ω = _ from e,tensor_integral _ _ _ _ (integrable_on_unit hx hf),
      intensityScale,ENNReal.toReal_ofReal (inv_nonneg.mpr (det_pos hx).le)]
    rfl
  exact ⟨(integrable_deviation hc hv ha hξ hi hf).restrict,(integral_congr_ae hdev.symm).trans hk⟩

theorem equal_integrals (hc : IsCompact Q) (hv : 0 < volume Q)
    (ha : Local.average π = target Q (pairLaw ξ κ))
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1)
    (hi : ∀ᵐ ω ∂(π : Measure Process), Identified (componentPairs π ω))
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ᵐ ω ∂(π : Measure Process), (∫ x, f x ∂recover (componentPairs π ω)) = ∫ x, f x ∂ξ := by
  have h := conditional_square hc hv ha hξ hi hf MeasurableSet.univ
  rw [preimage_univ,Measure.restrict_univ] at h
  have hp : ∀ᵐ ω ∂(π : Measure Process), 0 < weightOf (componentPairs π ω) := by
    filter_upwards [hi] with ω h
    obtain ⟨hμ,hd,hx,_⟩ := h
    exact inv_pos.mpr (det_pos hx)
  have hn : 0 ≤ᵐ[(π : Measure Process)] fun ω => deviation ξ f (componentPairs π ω) :=
    hp.mono fun _ h => mul_nonneg h.le (sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn h.1).mp h.2,hp] with ω he hh
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hh.ne'))

def probeHalf (q : ℚ) (n : ℕ) (x : ℝ) : ℝ :=
  thickenedIndicator (δ := 1/((n:ℝ)+1)) (by positivity) (Set.Iic (q:ℝ)) x

lemma probeHalf_cont (q : ℚ) (n : ℕ) : Continuous (probeHalf q n) :=
  NNReal.continuous_coe.comp (thickenedIndicator _ _).continuous

lemma half_limit (μ : Measure ℝ) [IsFiniteMeasure μ] (q : ℚ) :
    Tendsto (fun n => ∫ x, probeHalf q n x ∂μ) atTop (𝓝 (μ.real (Set.Iic (q:ℝ)))) :=
  tendsto_integral_thickenedIndicator_of_isClosed μ isClosed_Iic (fun n => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem component_identity (hc : IsCompact Q) (hv : 0 < volume Q)
    (ha : Local.average π = target Q (pairLaw ξ κ))
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1)
    (hi : ∀ᵐ ω ∂(π : Measure Process), Identified (componentPairs π ω)) :
    ∀ᵐ ω ∂(π : Measure Process), componentPairs π ω = gapProduct ξ (intensityScale ξ) := by
  have h := ae_all_iff.mpr fun q : ℚ => ae_all_iff.mpr fun n : ℕ =>
    equal_integrals hc hv ha hξ hi (probeHalf_cont q n)
  filter_upwards [hi,h] with ω hω h
  let m := recover (componentPairs π ω)
  obtain ⟨hm,hd,_,he⟩ := hω
  have e : m = ξ := by
    have he' := determined (μ := m) (ξ := ξ) (fun q => by
      rw [probReal_univ,mul_one]
      exact tendsto_nhds_unique (half_limit m q)
        ((half_limit ξ q).congr fun n => (h q n).symm))
    rwa [measure_univ,one_smul] at he'
  exact he.trans (congrArg (fun ν => gapProduct ν (intensityScale ν)) e)

end
end BLBC.Sweep.Local.AsWritten
