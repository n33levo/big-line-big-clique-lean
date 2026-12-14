import BLBC.Section8.Windows
import BLBC.Section8.Every

/-!
# Conditional intensity for arbitrary measurable tests on the plane
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Second ProbabilityTheory

def readView (ω : Process) (x : Marked) : View := (ω.1,x.1,x.2.1,x.2.2.1)

def translateTest (F : View → ℝ≥0∞) (h : Grid) := F ∘ translateView h

variable {ω : Process} {F : View → ℝ≥0∞} {π : ProbabilityMeasure Process} {Q : Set Pt}

lemma translateTest_meas (hf : Measurable F) (h : Grid) : Measurable (translateTest F h) :=
  hf.comp (translateView_cont h).measurable

lemma counting_windows (hw : validLists ω) (F : View → ℝ≥0∞) :
    (∫⁻ x, F (readView ω x) ∂counting ω) =
      ∑' h, observe (translateTest F h) (shift h ω) := by
  rw [counting,lintegral_sum_measure]
  refine tsum_congr fun h => ?_
  rw [lintegral_sum_measure,observe,size_shift,tsum_eq_sum (s := Finset.range (size ω h))]
  · refine sum_congr rfl fun k hk => ?_
    rw [contribution,ite_eq_left ((hw h k).mpr (mem_range.mp hk)),lintegral_dirac,view_shift]
    rfl
  · intro k hk
    rw [contribution,ite_eq_right (mt (hw h k).mp (mt mem_range.mpr hk)),lintegral_zero_measure]

lemma average_lintegral (π : ProbabilityMeasure Process) (hf : Measurable F) :
    (∫⁻ z, F z ∂average π) = ∫⁻ ω, observe F ω ∂(π : Measure Process) := by
  rw [average,Measure.lintegral_bind observed_meas.aemeasurable hf.aemeasurable]
  refine lintegral_congr fun ω => ?_
  rw [observed,lintegral_finsetSum_measure]
  exact sum_congr rfl fun _ _ => lintegral_dirac _ _

theorem plane_mean (hs : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process))
    (hw : ∀ᵐ ω ∂(π : Measure Process), validLists ω)
    {ν : Measure PairData} (ha : average π = target Q ν) (hf : Measurable F) :
    (∫⁻ ω, ∫⁻ x, F (readView ω x) ∂counting ω ∂(π : Measure Process)) =
      (volume Q)⁻¹ * ∫⁻ d in over Q, ∫⁻ z, F (assemble (d,z)) ∂volume ∂ν := by
  rw [lintegral_congr_ae (hw.mono fun _ h => counting_windows h F),
    lintegral_tsum (f := fun h ω => observe (translateTest F h) (shift h ω)) (fun h => ((observe_meas (translateTest_meas hf h)).comp
      (hs h).measurable).aemeasurable),← target_windows hf,← ha]
  apply tsum_congr
  intro h
  exact ((hs h).lintegral_comp (observe_meas (translateTest_meas hf h))).trans
    (average_lintegral π (translateTest_meas hf h)).symm

def spatialIntegral (F : View → ℝ≥0∞) (d : PairData) := ∫⁻ z, F (assemble (d,z))

lemma mean_over {ξ : Measure ℝ} [IsProbabilityMeasure ξ] {κ : VelocityKernel} [IsMarkovKernel κ]
    {G : PairData → ℝ≥0∞} (hg : Measurable G) (hQ : MeasurableSet Q) :
    (volume Q)⁻¹ * (∫⁻ d in over Q, G d ∂pairLaw ξ κ) =
      ∫⁻ q, mean ξ κ G q ∂centers Q := by
  rw [← lintegral_indicator (over_meas hQ),pairLaw_integral κ (hg.indicator (over_meas hQ)),
    centers,lintegral_smul_measure,smul_eq_mul,← lintegral_indicator hQ]
  congr 1
  apply lintegral_congr
  intro q
  by_cases h : q ∈ Q
  · have hh (b : Marks) : (q,b) ∈ over Q := h
    simp only [indicator_of_mem h,mean,pairDensity,indicator_of_mem (hh _)]
  · have hh (b : Marks) : (q,b) ∉ over Q := h
    simp only [indicator_of_notMem h,mean,pairDensity,indicator_of_notMem (hh _),
      mul_zero,lintegral_zero]

theorem intensity {ξ : Measure ℝ} [IsProbabilityMeasure ξ] {κ : VelocityKernel} [IsMarkovKernel κ]
    (hs : ∀ g, MeasurePreserving (shift g) (π : Measure Process) (π : Measure Process))
    (hw : ∀ᵐ ω ∂(π : Measure Process), validLists ω)
    (ha : average π = target Q (pairLaw ξ κ)) (hQ : MeasurableSet Q) (hf : Measurable F) :
    (∫⁻ ω, ∫⁻ x, F (readView ω x) ∂counting ω ∂(π : Measure Process)) =
      ∫⁻ q, mean ξ κ (spatialIntegral F) q ∂centers Q :=
  (plane_mean hs hw ha hf).trans (mean_over (G := spatialIntegral F)
    (hf.comp assemble_cont.measurable).lintegral_prod_right' hQ)

end
end BLBC.Sweep.Local

