import BLBC.Section8.GapProduct

/-!
# Removing the gap and symmetrizing

For a weighted product, this operation recovers the product itself,
including its scalar factor. Diffuseness is used precisely on the diagonal.
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000


def divided (P : Measure Pt) := P.withDensity (fun p => (positiveGap p)⁻¹)
def symmetric (P : Measure Pt) := divided P + (divided P).map Prod.swap

lemma divide_gap (μ : Measure ℝ) (c : ℝ≥0∞) :
    divided (gapProduct μ c) = (c • μ.prod μ).restrict increasingPairs := by
  have hm : Measurable (fun p => (positiveGap p)⁻¹) := positiveGap_meas.inv
  rw [divided,gapProduct,← withDensity_mul _ positiveGap_meas hm,← withDensity_indicator_one increasing_meas]
  congr 1
  ext p
  rw [Pi.mul_apply]
  by_cases h : p ∈ increasingPairs
  · rw [Set.indicator_of_mem h,Pi.one_apply]
    exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne' ENNReal.ofReal_ne_top
  · rw [Set.indicator_of_notMem h,positiveGap,
      ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_gt h)),zero_mul]

lemma unequal_ae (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  filter_upwards with x
  rw [ae_iff]
  simp

lemma symmetric_gap (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] (c : ℝ≥0∞) :
    symmetric (gapProduct μ c) = c • μ.prod μ := by
  have he : Prod.swap ⁻¹' increasingPairs =ᵐ[μ.prod μ] increasingPairsᶜ := by
    filter_upwards [unequal_ae μ] with p hp
    exact (show p.2 < p.1 ↔ ¬ p.1 < p.2 from ⟨fun h => h.not_gt,
      fun h => lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hp)⟩)
  have he' : Prod.swap ⁻¹' (Prod.swap ⁻¹' increasingPairs) = increasingPairs := by ext; simp
  have hm : ((μ.prod μ).restrict increasingPairs).map Prod.swap =
      (μ.prod μ).restrict increasingPairsᶜ := by
    have h := Measure.restrict_map (μ := μ.prod μ) measurable_swap
      (measurable_swap increasing_meas)
    rw [he',Measure.prod_swap,Measure.restrict_congr_set he] at h
    exact h.symm
  rw [symmetric,divide_gap,Measure.restrict_smul,Measure.map_smul _ measurable_swap.aemeasurable,
    hm,← smul_add,Measure.restrict_add_restrict_compl increasing_meas]

lemma restore_gap (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] (c : ℝ≥0∞) :
    (symmetric (gapProduct μ c)).withDensity positiveGap = gapProduct μ c := by
  rw [symmetric_gap,gapProduct]

lemma symmetric_apply (P : Measure Pt) {S : Set Pt} (hs : MeasurableSet S) :
    symmetric P S = (∫⁻ p in S, (positiveGap p)⁻¹ ∂P) +
      ∫⁻ p in Prod.swap ⁻¹' S, (positiveGap p)⁻¹ ∂P := by
  rw [symmetric,add_apply,Measure.map_apply measurable_swap hs,divided,
    withDensity_apply _ hs,withDensity_apply _ (measurable_swap hs)]

end
end BLBC.Sweep.Local

