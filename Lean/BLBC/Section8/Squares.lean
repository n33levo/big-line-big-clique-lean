import BLBC.Section8.Symmetrize

/-!
# Symmetrization commutes with averaging
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

variable {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} {P : Ω → Measure Pt}

lemma symmetric_meas : Measurable symmetric := by
  apply Measure.measurable_of_measurable_coe
  intro S hs
  simp_rw [symmetric_apply _ hs,← lintegral_indicator hs,← lintegral_indicator (measurable_swap hs)]
  exact (Measure.measurable_lintegral ((show Measurable (fun x => (positiveGap x)⁻¹) from positiveGap_meas.inv).indicator hs)).add
    (Measure.measurable_lintegral ((show Measurable (fun x => (positiveGap x)⁻¹) from positiveGap_meas.inv).indicator (measurable_swap hs)))

lemma symmetric_bind (hp : Measurable P) :
    π.bind (fun ω => symmetric (P ω)) = symmetric (π.bind P) := by
  ext S hs
  have h : Measurable (fun ω => symmetric (P ω)) := symmetric_meas.comp hp
  rw [Measure.bind_apply hs h.aemeasurable]
  simp_rw [symmetric_apply _ hs,← lintegral_indicator hs,← lintegral_indicator (measurable_swap hs)]
  rw [lintegral_add_left (f := fun ω => ∫⁻ p, S.indicator (fun x => (positiveGap x)⁻¹) p ∂P ω)
      ((Measure.measurable_lintegral
        ((show Measurable (fun x => (positiveGap x)⁻¹) from positiveGap_meas.inv).indicator hs)).comp hp),
    Measure.lintegral_bind hp.aemeasurable ((show Measurable (fun x => (positiveGap x)⁻¹) from positiveGap_meas.inv).indicator hs).aemeasurable,
    Measure.lintegral_bind hp.aemeasurable
      ((show Measurable (fun x => (positiveGap x)⁻¹) from positiveGap_meas.inv).indicator (measurable_swap hs)).aemeasurable]

lemma real_bind (hp : Measurable P) [IsFiniteMeasure (π.bind P)]
    {S : Set Pt} (hs : MeasurableSet S) :
    Integrable (fun ω => (P ω).real S) π ∧
      (∫ ω, (P ω).real S ∂π) = (π.bind P).real S := by
  have hm : AEMeasurable (fun ω => P ω S) π := ((Measure.measurable_coe hs).comp hp).aemeasurable
  have he := Measure.bind_apply (m := π) hs hp.aemeasurable
  have hf : (∫⁻ ω, P ω S ∂π) ≠ ∞ := by rw [← he]; exact measure_ne_top _ _
  exact ⟨integrable_toReal_of_lintegral_ne_top hm hf,
    (integral_toReal hm (ae_lt_top ((Measure.measurable_coe hs).comp hp) hf)).trans (congrArg ENNReal.toReal he.symm)⟩

end
end BLBC.Sweep.Local

