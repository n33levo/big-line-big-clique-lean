import BLBC.Section8.Linear
import Mathlib.Probability.Kernel.Condexp
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Integrable observations of the marked unit cell
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Spatial ProbabilityTheory

instance process_standard : StandardBorelSpace Process := by
  let _ := TopologicalSpace.metrizableSpaceMetric (Records × Signals)
  let _ : PolishSpace (Records × Signals) := by infer_instance
  let _ : PolishSpace Process := by infer_instance
  infer_instance

lemma detail_countable : SecondCountableTopology C(Details,ℝ) := by infer_instance

def detail (ω : Process) (k : ℕ) : Details := (atSlot ω 0 k).2

def readCell {M : Type} [AddCommMonoid M] (f : Details → M) (ω : Process) :=
  ∑ k ∈ Finset.range (size ω 0), f (detail ω k)

def listMeasure (ω : Process) : Measure Details :=
  ∑ k ∈ Finset.range (size ω 0), Measure.dirac (detail ω k)

def population (ω : Process) := (size ω 0 : ℝ)

lemma readCell_meas {M : Type} [AddCommMonoid M] [MeasurableSpace M] [MeasurableAdd₂ M]
    {f : Details → M} (hf : Measurable f) : Measurable (readCell f) := by
  let g := fun z : Process × ℕ => ∑ k ∈ Finset.range z.2, f (detail z.1 k)
  have hg : Measurable g := measurable_from_prod_countable_left fun n =>
    Finset.measurable_fun_sum (Finset.range n) fun k _ =>
      hf.comp (atSlot_cont 0 k).snd.measurable
  exact hg.comp (measurable_id.prodMk (size_meas 0))

lemma listMeasure_meas : Measurable listMeasure := by
  apply Measure.measurable_of_measurable_coe
  intro S hs
  simp only [listMeasure,sum_apply]
  exact readCell_meas ((Measure.measurable_coe hs).comp Measure.measurable_dirac)

lemma listMeasure_total (ω : Process) : listMeasure ω Set.univ = (size ω 0:ℝ≥0∞) := by
  simp [listMeasure,sum_apply]

lemma population_meas : Measurable population := (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (size_meas 0)

lemma population_int {π : ProbabilityMeasure Process} [IsFiniteMeasure (average π)] :
    Integrable population (π : Measure Process) := by
  have he := average_lintegral π (show Measurable (fun _ : View => (1:ℝ≥0∞)) from measurable_const)
  refine ⟨population_meas.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
  simp only [population,Real.norm_natCast,ENNReal.ofReal_natCast]
  simp only [lintegral_one,observe,sum_const,card_range,nsmul_eq_mul,mul_one] at he
  rw [← he]
  exact measure_lt_top _ _

lemma readCell_bound (f : C(Details,ℝ)) (ω : Process) :
    ‖readCell f ω‖ ≤ population ω * ‖f‖ := by
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum fun k _ => f.norm_coe_le_norm (detail ω k)).trans ?_
  simp [population]

lemma readCell_int {ν : Measure Process} (hi : Integrable population ν)
    (f : C(Details,ℝ)) : Integrable (readCell f) ν :=
  (hi.mul_const ‖f‖).mono' (readCell_meas f.continuous.measurable).aestronglyMeasurable
    (ae_of_all _ (readCell_bound f))

lemma list_lintegral (ω : Process) (F : Details → ℝ≥0∞) :
    (∫⁻ x, F x ∂listMeasure ω) = readCell F ω := by
  rw [listMeasure,lintegral_finsetSum_measure]
  exact sum_congr rfl fun _ _ => lintegral_dirac _ _

lemma bind_finite {ν : Measure Process} (hi : Integrable population ν) :
    IsFiniteMeasure (ν.bind listMeasure) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ listMeasure_meas.aemeasurable]
  have h := (hasFiniteIntegral_iff_norm _).mp hi.hasFiniteIntegral
  simpa only [listMeasure_total,population,Real.norm_natCast,ENNReal.ofReal_natCast] using h

end
end BLBC.Sweep.Local

