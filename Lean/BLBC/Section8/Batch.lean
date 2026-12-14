import BLBC.Section8.Component

/-!
# The marks in a square of unit cells

The measure retains multiplicity and is normalized by the number
of cells. Its continuous test integrals are the rectangular averages.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Spatial

def indices (k : ℕ) := Finset.range k ×ˢ Finset.range k

def visit (ω : Process) (g : Grid) (ij : ℕ × ℕ) :=
  shift (g + ((ij.1:ℤ),(ij.2:ℤ))) ω

def visitLaw (ω : Process) (g : Grid) (k : ℕ) : FiniteMeasure Process :=
  let _ := TopologicalSpace.metrizableSpaceMetric Process
  sample k (indices k) (visit ω g)

lemma visit_int (ω : Process) (g : Grid) (k : ℕ) :
    Integrable population (visitLaw ω g k : Measure Process) := by
  let _ := TopologicalSpace.metrizableSpaceMetric Process
  change Integrable population (sample k (indices k) (visit ω g) : Measure Process)
  unfold sample
  simp only [FiniteMeasure.toMeasure_mk]
  apply Integrable.smul_measure_nnreal
  exact integrable_finsetSum_measure.mpr fun i _ => integrable_dirac (by simp)

def batch (ω : Process) (g : Grid) (k : ℕ) : FiniteMeasure Details :=
  ⟨(visitLaw ω g k : Measure Process).bind listMeasure,bind_finite (visit_int _ _ _)⟩

theorem batch_integral (ω : Process) (g : Grid) (k : ℕ) (f : C(Details,ℝ)) :
    (∫ x, f x ∂(batch ω g k : Measure Details)) = Spatial.rect shift k k g (readCell f) ω := by
  let _ := TopologicalSpace.metrizableSpaceMetric Process
  rw [batch,FiniteMeasure.toMeasure_mk,bind_integral (visit_int ω g k)]
  change (∫ y, readCell f y ∂(sample k (indices k) (visit ω g) : Measure Process)) = _
  rw [sample_integral,indices,sum_product,Spatial.rect]
  simp only [visit,div_eq_inv_mul,sq,mul_inv,mul_assoc]

theorem batch_lintegral (ω : Process) (g : Grid) {k : ℕ} (hk : 0 < k)
    {F : Details → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, F x ∂(batch ω g k : Measure Details)) =
      ((k:ℝ≥0∞)^2)⁻¹ * ∑ ij ∈ indices k, readCell F (visit ω g ij) := by
  let _ := TopologicalSpace.metrizableSpaceMetric Process
  rw [batch,FiniteMeasure.toMeasure_mk,Measure.lintegral_bind
    listMeasure_meas.aemeasurable hf.aemeasurable]
  simp_rw [list_lintegral]
  exact sample_lintegral hk _ _ _

end
end BLBC.Sweep.Local

