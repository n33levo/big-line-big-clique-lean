import BLBC.Section8.Centered

/-!
# Rational closed half-lines determine the normalized base measure
-/
namespace BLBC.Sweep.Local
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

variable {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
  {P : Ω → Measure Pt} {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
  {b : ℝ≥0∞}

def GapForm (P : Measure Pt) : Prop :=
  ∃ (μ : Measure ℝ) (c : ℝ), IsFiniteMeasure μ ∧ NullSingletonClass μ ∧
    0 < c ∧ P = gapProduct μ (ENNReal.ofReal c)

omit [NullSingletonClass ξ] in
lemma determined {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ q : ℚ, μ.real (Set.Iic (q:ℝ)) = ξ.real (Set.Iic (q:ℝ)) * μ.real Set.univ) :
    μ = μ Set.univ • ξ := by
  refine ext_of_generate_finite _ Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat ?_
    (by simp)
  intro S hs
  obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hs
  obtain rfl : S = Set.Iic (q:ℝ) := hq
  have he := congrArg ENNReal.ofReal (h q)
  rw [Measure.real_def,Measure.real_def,Measure.real_def,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _),
    mul_comm] at he
  exact he


end
end BLBC.Sweep.Local
