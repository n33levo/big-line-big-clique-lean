import BLBC.Section9.CenterFiber

/-!
# Removing the ordered density from projected endpoints
-/
namespace BLBC.Sweep.Layers
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]

def twoTerms (ξ : Measure ℝ) (F : Pt × Pt → ℝ≥0∞) (p : Pt × Pt) :=
  (Second.jac ξ (p.1.1,p.2.1))⁻¹ * (F p + F p.swap)

lemma twoTerms_meas (ξ : Measure ℝ) {F : Pt × Pt → ℝ≥0∞} (hf : Measurable F) :
    Measurable (twoTerms ξ F) :=
  ((jac_meas ξ).comp (measurable_fst.fst.prodMk measurable_snd.fst)).inv.mul
    (hf.add (hf.comp measurable_swap))

lemma independent_x {m : Measure Pt} [IsProbabilityMeasure m] (he : m.fst = ξ) :
    ∀ᵐ p ∂m.prod m, p.1.1 ≠ p.2.1 := by
  have h : ∀ᵐ p ∂(m.map Prod.fst).prod (m.map Prod.fst), p.1 ≠ p.2 := by
    change m.map Prod.fst = _ at he
    rw [he]
    exact unequal_ae ξ
  rw [Measure.map_prod_map _ _ measurable_fst measurable_fst] at h
  exact (ae_map_iff (measurable_fst.prodMap measurable_fst).aemeasurable
    (measurableSet_eq_fun measurable_fst measurable_snd).compl).mp h

lemma cancel_ordered (hξ : ∀ᵐ t ∂ξ, t ∈ Icc (0:ℝ) 1) (F : Pt × Pt → ℝ≥0∞) (p : Pt × Pt) :
    Second.jac ξ (p.1.1,p.2.1) * twoTerms ξ F p =
      (if p.1.1 < p.2.1 then F p else 0) + (if p.1.1 < p.2.1 then F p.swap else 0) := by
  by_cases h : p.1.1 < p.2.1
  · rw [ite_eq_left h,ite_eq_left h,twoTerms]
    exact ENNReal.mul_inv_cancel_left
      (ENNReal.ofReal_pos.mpr (div_pos (sub_pos.mpr h) (det_pos hξ))).ne' ENNReal.ofReal_ne_top
  · rw [ite_eq_right h,ite_eq_right h,Second.jac,ENNReal.ofReal_eq_zero.mpr
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h)) (det_pos hξ).le)]
    simp

lemma recover_product (hξ : ∀ᵐ t ∂ξ, t ∈ Icc (0:ℝ) 1)
    {m : Measure Pt} [IsProbabilityMeasure m] (he : m.fst = ξ)
    {F : Pt × Pt → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ p, Second.jac ξ (p.1.1,p.2.1) * twoTerms ξ F p ∂m.prod m) = ∫⁻ p, F p ∂m.prod m := by
  let g := fun p : Pt × Pt => if p.1.1 < p.2.1 then F p else 0
  let h := fun p : Pt × Pt => if p.1.1 < p.2.1 then F p.swap else 0
  have hg : Measurable g := Measurable.ite (measurableSet_lt measurable_fst.fst measurable_snd.fst)
    hf measurable_const
  rw [lintegral_congr (cancel_ordered hξ F)]
  change (∫⁻ p, g p + h p ∂m.prod m) = _
  rw [lintegral_add_left hg,← lintegral_prod_swap h,← lintegral_add_left hg]
  apply lintegral_congr_ae
  filter_upwards [independent_x he] with p hp
  rcases hp.lt_or_gt with h'|h' <;> simp [g,h,h',h'.not_gt]

end
end BLBC.Sweep.Layers

