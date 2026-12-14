import BLBC.Section8.Observable

/-!
# Integration against the mean of the marked cell
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Spatial ProbabilityTheory

variable {ν : Measure Process}

lemma bind_nonneg {f : C(Details,ℝ)} (hp : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂ν.bind listMeasure) = ∫ ω, readCell f ω ∂ν := by
  have hn : ∀ ω, 0 ≤ readCell f ω := fun _ => sum_nonneg fun _ _ => hp _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) f.continuous.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn)
      (readCell_meas f.continuous.measurable).aestronglyMeasurable,
    Measure.lintegral_bind listMeasure_meas.aemeasurable
      f.continuous.measurable.ennreal_ofReal.aemeasurable]
  apply congrArg ENNReal.toReal
  refine lintegral_congr fun ω => ?_
  rw [list_lintegral,readCell,readCell,ENNReal.ofReal_sum_of_nonneg (fun _ _ => hp _)]

theorem bind_integral (hi : Integrable population ν) (f : C(Details,ℝ)) :
    (∫ x, f x ∂ν.bind listMeasure) = ∫ ω, readCell f ω ∂ν := by
  let _ := bind_finite hi
  let g := ContinuousMap.const Details ‖f‖
  have hg (x : Details) : 0 ≤ g x := norm_nonneg f
  have hp (x : Details) : 0 ≤ (f+g) x := by
    have h := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs,abs_le] at h
    change 0 ≤ f x + ‖f‖
    linarith [h.1]
  have he := bind_nonneg (ν := ν) hp
  have ha : readCell ⇑(f+g) = readCell f + readCell g := by
    ext
    simp [readCell,sum_add_distrib]
  have hfi : Integrable (⇑f) (ν.bind listMeasure) := f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hgi : Integrable (⇑g) (ν.bind listMeasure) := integrable_const _
  simp only [ha,ContinuousMap.add_apply,Pi.add_apply] at he
  rw [integral_add hfi hgi,integral_add (readCell_int hi f) (readCell_int hi g),
    bind_nonneg hg] at he
  exact add_right_cancel he

end
end BLBC.Sweep.Local

