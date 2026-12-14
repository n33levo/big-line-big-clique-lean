import BLBC.Section8.Squares

/-!
# Centered rectangle tests have vanishing second moment
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

def squareTest (S : Set ℝ) (a : ℝ) (Y : Measure Pt) :=
  Y.real (S ×ˢ S) - (2*a) * Y.real (S ×ˢ Set.univ) +
    a^2 * Y.real (Set.univ ×ˢ Set.univ)

lemma squareTest_eq (S : Set ℝ) (a : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] (c : ℝ≥0∞) :
    squareTest S a (c • μ.prod μ) = c.toReal * (μ.real S - a * μ.real Set.univ)^2 := by
  simp only [squareTest,Measure.real_def,smul_apply,smul_eq_mul,Measure.prod_prod,
    ENNReal.toReal_mul]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
  {Y : Ω → Measure Pt} {ξ : Measure ℝ} [IsProbabilityMeasure ξ] {b : ℝ≥0∞}

lemma squareTest_expectation (hy : Measurable Y) [IsFiniteMeasure (π.bind Y)]
    {S : Set ℝ} (hs : MeasurableSet S) (a : ℝ) :
    Integrable (fun ω => squareTest S a (Y ω)) π ∧
    (∫ ω, squareTest S a (Y ω) ∂π) = squareTest S a (π.bind Y) := by
  obtain ⟨h₁,e₁⟩ := real_bind (π := π) hy (hs.prod hs)
  obtain ⟨h₂,e₂⟩ := real_bind (π := π) hy (hs.prod (MeasurableSet.univ (α := ℝ)))
  obtain ⟨h₃,e₃⟩ := real_bind (π := π) hy (MeasurableSet.univ.prod MeasurableSet.univ)
  have h : Integrable (fun ω => (Y ω).real (S ×ˢ S) - 2*a*(Y ω).real (S ×ˢ Set.univ)) π := h₁.sub (h₂.const_mul (2*a))
  refine ⟨h.add (h₃.const_mul (a^2)),?_⟩
  unfold squareTest
  rw [integral_add h (h₃.const_mul (a^2)),integral_sub h₁ (h₂.const_mul (2*a)),
    integral_const_mul,integral_const_mul,e₁,e₂,e₃]

def ProductForm (Y : Measure Pt) : Prop :=
  ∃ (μ : Measure ℝ) (c : ℝ≥0∞), IsFiniteMeasure μ ∧ Y = c • μ.prod μ

lemma squareTest_zero (hy : Measurable Y) (hb : b ≠ ∞)
    (he : π.bind Y = b • ξ.prod ξ) (hp : ∀ᵐ ω ∂π, ProductForm (Y ω))
    {S : Set ℝ} (hs : MeasurableSet S) :
    ∀ᵐ ω ∂π, squareTest S (ξ.real S) (Y ω) = 0 := by
  have : IsFiniteMeasure (π.bind Y) := by
    refine ⟨?_⟩
    rw [he,smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hb) (measure_lt_top _ _)
  obtain ⟨hi,ei⟩ := squareTest_expectation (π := π) hy hs (ξ.real S)
  have hn : 0 ≤ᵐ[π] fun ω => squareTest S (ξ.real S) (Y ω) := by
    filter_upwards [hp] with ω h
    obtain ⟨μ,c,hμ,ec⟩ := h
    rw [ec,squareTest_eq]
    exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  rw [he,squareTest_eq,show ξ.real Set.univ = 1 by simp [Measure.real_def],mul_one,
    sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero] at ei
  exact (integral_eq_zero_iff_of_nonneg_ae hn hi).mp ei

end
end BLBC.Sweep.Local

