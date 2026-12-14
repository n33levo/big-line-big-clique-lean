import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Regular
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Compactness and comparison for the finite measures in the sweeps
-/
namespace BLBC.Sweep
open MeasureTheory Topology Filter Finset BoundedContinuousFunction
open scoped NNReal ENNReal
noncomputable section

variable {E : Type} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
  [SecondCountableTopology E] [LocallyCompactSpace E]

/-- The order of finite measures can be checked on nonnegative tests of norm at most one. -/
lemma measure_le_tests {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : E →ᵇ ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν) : μ ≤ ν := by
  refine Measure.le_iff.mpr fun s _ => ?_
  rw [s.measure_eq_iInf_isOpen ν]
  refine le_iInf fun U => le_iInf fun hs => le_iInf fun hu => (measure_mono hs).trans ?_
  rw [hu.measure_eq_biSup_integral_continuous μ,hu.measure_eq_biSup_integral_continuous ν]
  refine iSup_le fun f => iSup_le fun hf => iSup_le fun he => iSup_le fun hn =>
    iSup_le fun hl => ?_
  let g : E →ᵇ ℝ := {
    toFun := f
    continuous_toFun := hf
    map_bounded' := by
      refine ⟨1,fun x y => ?_⟩
      have h₁ : 0 ≤ f x := hn x
      have h₂ : 0 ≤ f y := hn y
      have h₃ : f x ≤ 1 := hl x
      have h₄ : f y ≤ 1 := hl y
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith }
  exact le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le he (le_iSup_of_le hn
    (le_iSup_of_le hl (ENNReal.ofReal_le_ofReal (h g hn hl))))))

omit [LocallyCompactSpace E] in
/-- Work with mass and normalized probability separately, so only metrizability
of the space of probability measures is needed. The zero case is allowed. -/
lemma extract_finite [Nonempty E] {K : Set E} (hK : IsCompact K)
    (μ : ℕ → FiniteMeasure E) (hb : ∀ n, (μ n).mass ≤ 1)
    (hs : ∀ n, μ n Kᶜ = 0) :
    ∃ ν : FiniteMeasure E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  let F := insert (Nonempty.some (inferInstance : Nonempty E)) K
  have hF : IsCompact F := hK.insert _
  have hcompact := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (u := fun _ => 0) (K := fun _ => F) tendsto_const_nhds (fun _ => hF) (.inl inferInstance)
  let g := fun n => ((μ n).mass, (μ n).normalize)
  have hg : ∀ n, g n ∈ Set.Icc (0:ℝ≥0) 1 ×ˢ
      {ν : ProbabilityMeasure E | ∀ _ : ℕ, ν Fᶜ ≤ 0} := by
    intro n
    refine ⟨⟨bot_le,hb n⟩,fun _ => le_of_eq ?_⟩
    change (μ n).normalize Fᶜ = 0
    rcases eq_or_ne (μ n) 0 with h|h
    · rw [h]
      simp [FiniteMeasure.normalize, F]
    rw [(μ n).normalize_eq_of_ne_zero h]
    have hz : μ n Fᶜ = 0 := by
      apply le_antisymm _ (bot_le)
      change μ n Fᶜ ≤ 0
      rw [← hs n, ← ENNReal.coe_le_coe, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact measure_mono (Set.compl_subset_compl.mpr (Set.subset_insert _ _))
    rw [hz,mul_zero]
  obtain ⟨⟨r,ν⟩,_,φ,hφ,ht⟩ := (isCompact_Icc.prod hcompact).tendsto_subseq hg
  refine ⟨r • ν.toFiniteMeasure,φ,hφ,?_⟩
  have hν := (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto ν).comp ht.snd_nhds
  apply (ht.fst_nhds.smul hν).congr'
  exact Eventually.of_forall fun n => (μ (φ n)).self_eq_mass_smul_normalize.symm

variable {ι : Type}
omit [LocallyCompactSpace E] [SecondCountableTopology E]

/-- Each label has mass n⁻². -/
def sample (n : ℕ) (S : Finset ι) (f : ι → E) : FiniteMeasure E :=
  ⟨((n:ℝ≥0)^2)⁻¹ • ∑ i ∈ S, Measure.dirac (f i), by infer_instance⟩

lemma sample_integral (n : ℕ) (S : Finset ι) (f : ι → E) (g : E → ℝ) :
    (∫ x, g x ∂(sample n S f)) = (∑ i ∈ S, g (f i)) / (n:ℝ)^2 := by
  simp only [sample, FiniteMeasure.toMeasure_mk, integral_smul_nnreal_measure,
    integral_finsetSum_measure (s := S) (μ := fun i => Measure.dirac (f i))
      (f := g) (fun i _ => integrable_dirac (by simp)),
    integral_dirac, NNReal.smul_def, smul_eq_mul,NNReal.coe_inv,NNReal.coe_pow,NNReal.coe_natCast]
  rw [div_eq_inv_mul]

lemma sample_outside (n : ℕ) (S : Finset ι) (f : ι → E)
    {K : Set E} (h : ∀ i ∈ S, f i ∈ K) : sample n S f Kᶜ = 0 := by
  rw [FiniteMeasure.null_iff_toMeasure_null]
  simp only [sample,FiniteMeasure.toMeasure_mk,smul_apply,sum_apply]
  rw [sum_eq_zero (fun i hi => by simp [h i hi]), smul_zero]

lemma sample_mass (n : ℕ) (S : Finset ι) (f : ι → E) :
    ((sample n S f).mass : ℝ) = S.card / (n:ℝ)^2 := by
  simpa [FiniteMeasure.mass] using sample_integral n S f (fun _ => 1)

end
end BLBC.Sweep
