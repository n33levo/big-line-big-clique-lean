import BLBC.Section8.Factor

/-!
# The ordered pair measure is a weighted product

We keep the underlying one-dimensional measure unnormalized.
This avoids any choice of measurable columns as the outcome varies.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


def positiveGap (p : Pt) := ENNReal.ofReal (p.2-p.1)
def gapProduct (μ : Measure ℝ) (c : ℝ≥0∞) := (c • μ.prod μ).withDensity positiveGap

lemma positiveGap_meas : Measurable positiveGap :=
  (measurable_snd.sub measurable_fst).ennreal_ofReal

variable {P : Measure Pt} [IsFiniteMeasure P] {l : CutFamily} {x z y : ℝ}

lemma ordered_density (h : Rectangles P) (ho : ∀ᵐ p ∂P, orderedEnds p) :
    P = ((rho P).prod (rho P)).withDensity
      (increasingPairs.indicator (fun p => ENNReal.ofReal (detField P p))) := by
  ext S hs
  rw [withDensity_apply _ hs,lintegral_indicator increasing_meas,
    Measure.restrict_restrict increasing_meas,Set.inter_comm]
  have hh : ∀ᵐ p ∂((rho P).prod (rho P)).restrict (S ∩ increasingPairs), 0 ≤ detField P p := by
    filter_upwards [ae_restrict_of_ae (detField_nonneg h ho),
      ae_restrict_mem (hs.inter increasing_meas)] with p he hp using he hp.2
  rw [← ofReal_integral_eq_lintegral_ofReal (detField_integrable P).integrableOn hh,
    pair_density h ho hs,Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma gapProduct_eq (μ : Measure ℝ) [IsFiniteMeasure μ] {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) (c : ℝ≥0∞) :
    gapProduct (μ.withDensity f) c = (μ.prod μ).withDensity
      (fun p => c * (f p.1 * f p.2 * positiveGap p)) := by
  have hm : Measurable (fun p : Pt => f p.1 * f p.2) :=
    (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  rw [gapProduct,prod_withDensity hf hf,withDensity_smul_measure]
  have hg : Measurable ((fun p : Pt => f p.1 * f p.2) * positiveGap) := hm.mul positiveGap_meas
  rw [← withDensity_mul _ hm positiveGap_meas,← withDensity_smul c hg]
  rfl

theorem component_product (h : Rectangles P) (ho : ∀ᵐ p ∂P, orderedEnds p)
    (ht : ∀ᵐ r ∂rho P, Typical P r) (hc : ColumnRanks P x z y)
    (hl : comparesAt l P x z y) :
    P = gapProduct (baseLaw P x z y) (ENNReal.ofReal (densityFactor P x z y)) := by
  apply (ordered_density h ho).trans
  rw [baseLaw,gapProduct_eq _ (multiplier_meas _ _ _ _).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
    Measure.quasiMeasurePreserving_snd.ae ht] with p h₁ h₂
  by_cases hp : p.1 < p.2
  · rw [Set.indicator_of_mem (show p ∈ increasingPairs from hp),factorization hc hl h₁ h₂,
      ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hp.le) (factor_pos hc).le),
      ENNReal.ofReal_mul (sub_nonneg.mpr hp.le),
      ENNReal.ofReal_mul (proportional hc hl h₁).1,positiveGap]
    ac_rfl
  · rw [Set.indicator_of_notMem (show p ∉ increasingPairs from hp),positiveGap,
      ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_gt hp)),mul_zero,mul_zero]

end
end BLBC.Sweep.Local

