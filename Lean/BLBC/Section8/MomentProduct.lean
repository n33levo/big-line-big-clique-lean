import BLBC.Section8.MeanProduct

/-!
# Bracket against a gap-weighted product
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Second

variable {ξ : Measure ℝ} [IsProbabilityMeasure ξ] {f g : ℝ → ℝ}

lemma integrable_on_square (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) {F : Pt → ℝ} (hf : Continuous F) :
    Integrable F (ξ.prod ξ) := by
  have hm : ∀ᵐ p ∂ξ.prod ξ, p ∈ square :=
    (Measure.quasiMeasurePreserving_fst.ae hξ).and (Measure.quasiMeasurePreserving_snd.ae hξ)
  have hi : IntegrableOn F square (ξ.prod ξ) := hf.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hm] at hi

def highTerm (f g : ℝ → ℝ) (p : Pt) :=
  max (p.2-p.1) 0 * (f p.1 * g p.2)

lemma bracket_product (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1)
    (hf : Continuous f) (hg : Continuous g) (c : ℝ≥0∞) :
    bracket (gapProduct ξ c) f g = c.toReal *
      ((∫ x, f x ∂ξ) * (∫ y, y * g y ∂ξ) - (∫ x, x * f x ∂ξ) * (∫ y, g y ∂ξ)) := by
  have hi {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
      Integrable (highTerm u v) (ξ.prod ξ) := integrable_on_square hξ (by unfold highTerm; fun_prop)
  have hswap : Integrable (fun z : Pt => highTerm g f z.swap) (ξ.prod ξ) :=
    integrable_on_square hξ (by unfold highTerm; fun_prop)
  rw [bracket,gapProduct,withDensity_smul_measure,integral_smul_measure,smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul positiveGap_meas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  calc
    _ = ∫ p, highTerm f g p - highTerm g f p ∂ξ.prod ξ := by
      apply integral_congr_ae
      filter_upwards with p
      simp only [smul_eq_mul,positiveGap,ENNReal.toReal_ofReal',wedge,highTerm]
      ring
    _ = ∫ p, highTerm f g p - highTerm g f p.swap ∂ξ.prod ξ := by
      rw [integral_sub (hi hf hg) (hi hg hf),integral_sub (hi hf hg) hswap,integral_prod_swap]
    _ = ∫ p, (f p.1 * (p.2 * g p.2)) - ((p.1 * f p.1) * g p.2) ∂ξ.prod ξ := by
      apply integral_congr_ae
      filter_upwards with p
      simp only [highTerm,Prod.fst_swap,Prod.snd_swap]
      rcases le_total p.1 p.2 with h | h
      · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
        ring
      · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
        ring
    _ = _ := by
      rw [integral_sub (integrable_on_square hξ (by fun_prop)) (integrable_on_square hξ (by fun_prop)),
        integral_prod_mul f (fun y => y*g y),integral_prod_mul (fun x => x*f x) g]

end
end BLBC.Sweep.Local

