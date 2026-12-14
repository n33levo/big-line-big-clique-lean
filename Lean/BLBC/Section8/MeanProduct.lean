import BLBC.Section8.EndpointMean

/-!
# The mean of the component pair intensities
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Second ProbabilityTheory

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {κ : VelocityKernel} [IsMarkovKernel κ] {Q : Set Pt} {m : ProbabilityMeasure Pt}
  {π : ProbabilityMeasure Process}

def componentPairs (π : ProbabilityMeasure Process) (ω : Process) :=
  pairCount (component π ω)

lemma componentPairs_meas (π : ProbabilityMeasure Process) : Measurable (componentPairs π) :=
  (Measure.measurable_map _ pairAbscissas_cont.measurable).comp (component_meas π)

lemma componentPairs_mean (π : ProbabilityMeasure Process) :
    (π : Measure Process).bind (componentPairs π) = (average π).map abscissasOf := by
  have he : (π : Measure Process).bind (componentPairs π) =
      ((π : Measure Process).bind listMeasure).map pairAbscissas := by
    rw [← component_total,Measure.map_bind (component_meas π).aemeasurable
      pairAbscissas_cont.measurable.aemeasurable]
    rfl
  rw [he]
  ext S hs
  let g := S.indicator (fun _ : Pt => (1:ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs,← lintegral_indicator_one hs,
    lintegral_map (f := S.indicator 1) hg pairAbscissas_cont.measurable,lintegral_map (f := S.indicator 1) hg abscissasOf_meas,
    Measure.lintegral_bind (f := fun x => S.indicator 1 (pairAbscissas x)) listMeasure_meas.aemeasurable (hg.comp
      pairAbscissas_cont.measurable).aemeasurable,
    average_lintegral π (F := fun z => S.indicator 1 (abscissasOf z)) (hg.comp abscissasOf_meas)]
  apply lintegral_congr
  intro ω
  rw [list_lintegral]
  rfl

theorem mean_pair_law (hm : (m : Measure Pt) = centers Q) (hQ : MeasurableSet Q)
    (hξ : ∀ᵐ x ∂ξ, x ∈ Set.Icc (0:ℝ) 1) (ha : average π = target Q (pairLaw ξ κ)) :
    (π : Measure Process).bind (componentPairs π) = gapProduct ξ (intensityScale ξ) := by
  rw [componentPairs_mean]
  ext S hs
  rw [← lintegral_indicator_one hs,← lintegral_indicator_one hs,
    lintegral_map (f := S.indicator 1) (measurable_const.indicator hs) abscissasOf_meas]
  exact position_lintegral hm hQ hξ ha (measurable_const.indicator hs)

end
end BLBC.Sweep.Local

