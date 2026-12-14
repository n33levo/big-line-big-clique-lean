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

theorem same_base (hp : Measurable P) (hb : b ≠ ∞)
    (he : π.bind P = gapProduct ξ b) (hf : ∀ᵐ ω ∂π, GapForm (P ω)) :
    ∀ᵐ ω ∂π, ∃ c, P ω = gapProduct ξ c := by
  have hs : π.bind (fun ω => symmetric (P ω)) = b • ξ.prod ξ := by
    rw [symmetric_bind hp,he,symmetric_gap]
  have hm : Measurable (fun ω => symmetric (P ω)) := symmetric_meas.comp hp
  have hy : ∀ᵐ ω ∂π, ProductForm (symmetric (P ω)) := by
    filter_upwards [hf] with ω h
    obtain ⟨μ,c,hμ,hd,_,ec⟩ := h
    exact ⟨μ,ENNReal.ofReal c,hμ,by rw [ec,symmetric_gap]⟩
  have hz := ae_all_iff.mpr fun q : ℚ =>
    squareTest_zero hm hb hs hy (measurableSet_Iic (a := (q:ℝ)))
  filter_upwards [hf,hz] with ω h hω
  obtain ⟨μ,c,hμ,hd,hc,ec⟩ := h
  have hdet : μ = μ Set.univ • ξ := by
    apply determined
    intro q
    have hh := hω q
    rw [ec,symmetric_gap,squareTest_eq,ENNReal.toReal_ofReal hc.le] at hh
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left hc.ne'))
  refine ⟨ENNReal.ofReal c * (μ Set.univ * μ Set.univ),?_⟩
  rw [ec,gapProduct,gapProduct,show μ.prod μ = (μ Set.univ • ξ).prod (μ Set.univ • ξ) from
    congrArg (fun ν : Measure ℝ => ν.prod ν) hdet,Measure.prod_smul_right,
    Measure.prod_smul_left,smul_smul,smul_smul,mul_assoc]

end
end BLBC.Sweep.Local

