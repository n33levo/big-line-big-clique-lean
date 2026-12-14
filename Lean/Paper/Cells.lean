import Manuscript.Linear
import Paper.Products
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The cell observables in Lemma 11.1 are integrals of the actual a.e.
gradient. We identify the one-dimensional derivatives on almost every
slice before translating and dilating. -/
namespace BLBC.Sweep.Local.Paper
open Classical MeasureTheory Filter Topology Set Metric Finset Spatial Manuscript Jacobian.Paper
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 3500
attribute [local instance] Jacobian.Manuscript.haar
variable {π : ProbabilityMeasure Process} {ω : Process} {i : Test} {b : Bool}
  {f : Pt → ℝ} {C : ℝ≥0}

open Jacobian.Paper renaming coord → gradComp
lemma coord_on (hf : LipschitzWith C f) (b : Bool) {s : Set Pt}
    (hs : volume s ≠ ∞) : IntegrableOn (gradComp b f) s := by
  exact (integrableOn_const (C := (C:ℝ)) hs).mono' (coord_meas b f).aestronglyMeasurable
    (.of_forall (coord_bd b hf))

lemma slicing (i : Test) (ω : Process) (b : Bool) :
    (∫ x in unitCell, gradComp b (U i ω) x) = cellDerivative i b ω := by
  let P := fun t s : ℝ => t • vector (axisDir (!b)) + s • vector (axisDir b)
  have h0 : window 0 = unitCell := by simp [window,vector_zero]
  have hi := coord_on (U_lip i ω) b (s := unitCell) (by rw [← h0,window_volume]; simp)
  have hd := (U_lip i ω).ae_differentiableAt (μ := volume)
  rw [Measure.volume_eq_prod] at hd
  have hd' : ∀ᵐ t : ℝ, ∀ᵐ s : ℝ, DifferentiableAt ℝ (U i ω) (P t s) := by
    cases b
    · simpa [P,axisDir,east,north,vector,Prod.mk_add_mk] using Measure.ae_ae_of_ae_prod hd
    · have h := Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)).quasiMeasurePreserving.ae hd)
      simpa [P,axisDir,east,north,vector,Prod.mk_add_mk] using h
  have he : (∫ x in unitCell, gradComp b (U i ω) x) =
      ∫ t in Set.Ico (0:ℝ) 1, ∫ s in Set.Ico (0:ℝ) 1, gradComp b (U i ω) (P t s) := by
    unfold IntegrableOn at hi
    rw [unitCell,Measure.volume_eq_prod,← Measure.prod_restrict] at hi ⊢
    cases b
    · rw [integral_prod _ hi]
      simp [P,axisDir,east,north,vector,Prod.mk_add_mk]
    · rw [integral_prod_symm _ hi]
      simp [P,axisDir,east,north,vector,Prod.mk_add_mk]
  rw [he,cellDerivative,integral_Icc_eq_integral_Ico]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hd'] with t ht
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae ht] with s hs
  have hu : HasDerivAt (P t) (vector (axisDir b)) s := by
    simpa only [P,one_smul] using
      (((hasDerivAt_id' s).smul_const (vector (axisDir b))).const_add (t • vector (axisDir (!b))))
  have e := (hs.hasFDerivAt.comp_hasDerivAt s hu).deriv
  change gradComp b (U i ω) (P t s) = deriv (U i ω ∘ P t) s
  rw [e]
  cases b <;> simp [gradComp,partials,vector,axisDir,east,north]

lemma translated (i : Test) (ω : Process) (b : Bool) (h : Grid) :
    (∫ x in window h, gradComp b (U i ω) x) = cellDerivative i b (shift h ω) := by
  rw [← slicing,← integral_indicator (window_meas h),← integral_add_right_eq_self _ (vector h),
    ← integral_indicator (show MeasurableSet unitCell from measurableSet_Ico.prod measurableSet_Ico)]
  have hd := (measurePreserving_add_right (volume : Measure Pt) (vector h)).quasiMeasurePreserving.ae
    ((U_lip i ω).ae_differentiableAt (μ := volume))
  apply integral_congr_ae
  filter_upwards [hd] with x hx
  have he : fderiv ℝ (U i (shift h ω)) x = fderiv ℝ (U i ω) (x + vector h) := by
    have ha := (hasFDerivAt_id (𝕜 := ℝ) x).add_const (vector h)
    have hh := (hx.hasFDerivAt.comp x ha).sub_const (U i ω (vector h))
    exact hh.fderiv.trans (by rfl)
  simp [window,Set.indicator,gradComp,partials,he]

lemma dilated (i : Test) (ω : Process) (b : Bool) {R : ℕ} (hR : 0 < R) :
    gradComp b (blow i ω R) =ᵐ[volume] fun x => gradComp b (U i ω) ((R:ℝ) • x) := by
  have hr : (R:ℝ) ≠ 0 := by positivity
  filter_upwards [(Measure.quasiMeasurePreserving_smul volume hr).ae
    ((U_lip i ω).ae_differentiableAt (μ := volume))] with x hx
  have he : fderiv ℝ (blow i ω R) x = fderiv ℝ (U i ω) ((R:ℝ) • x) := by
    have ha := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul (R:ℝ)
    have hh := (hx.hasFDerivAt.comp x ha).const_smul (R:ℝ)⁻¹
    exact hh.fderiv.trans (by apply ContinuousLinearMap.ext; intro z; simp [hr])
  simp [gradComp,partials,he]

end
end BLBC.Sweep.Local.Paper
