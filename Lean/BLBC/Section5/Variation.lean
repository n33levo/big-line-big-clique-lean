import BLBC.Section5.Reflection
import BLBC.Section5.Vector
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# The finite vector measure D and its total variation
-/
namespace BLBC.Sweep
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section

def rankDerivative (P : Measure Pt) : VectorMeasure ℝ Pt where
  measureOf' := onSet P
  empty' := Prod.ext (derivative P).1.empty' (derivative P).2.empty'
  not_measurable' _ h := Prod.ext ((derivative P).1.not_measurable h)
    ((derivative P).2.not_measurable h)
  m_iUnion' _ h hd := ((derivative P).1.m_iUnion h hd).prodMk ((derivative P).2.m_iUnion h hd)

lemma rankDerivative_apply (P : Measure Pt) (S : Set ℝ) : rankDerivative P S = onSet P S := rfl

instance (P : Measure Pt) : IsFiniteMeasure (rankDerivative P).variation := by
  let := finite_variation (derivative P).1
  let := finite_variation (derivative P).2
  apply isFiniteMeasure_of_le ((derivative P).1.variation + (derivative P).2.variation)
  apply VectorMeasure.variation_le_of_forall_eNorm_le
  intro S _
  rw [rankDerivative_apply,← ofReal_norm,Prod.norm_def,ENNReal.ofReal_max,ofReal_norm,
    ofReal_norm,add_apply]
  exact max_le (((derivative P).1.eNorm_measure_le_variation S).trans le_self_add)
    (((derivative P).2.eNorm_measure_le_variation S).trans le_add_self)

theorem noAtoms_real (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    NoAtoms μ := by
  apply NoAtoms.mk'
  intro S _ hs
  let ν := μ.restrict S
  have hn : NeZero ν := by
    constructor
    intro hz
    apply hs.ne'
    rw [← Measure.restrict_apply_univ]
    exact congrArg (fun m : Measure ℝ => m univ) hz
  have hν : ∀ᵐ y ∂ν, y ∈ ν.support := Measure.support_mem_ae
  obtain ⟨x,hx⟩ := hν.exists
  obtain ⟨y,hy,hne⟩ := (hν.and (measure_eq_zero_iff_ae_notMem.mp (measure_singleton
    (μ := ν) x))).exists
  obtain ⟨U,V,hu,hv,hux,hvy,hd⟩ := t2_separation (show x ≠ y from Ne.symm hne)
  have hU := (Measure.mem_support_iff_forall _).mp hx U (hu.mem_nhds hux)
  have hV := (Measure.mem_support_iff_forall _).mp hy V (hv.mem_nhds hvy)
  have hlt : ν U < ν univ := calc
    _ < ν U + ν V := ENNReal.lt_add_right (measure_ne_top _ _) hV.ne'
    _ = ν (U ∪ V) := (measure_union hd hv.measurableSet).symm
    _ ≤ _ := measure_mono (subset_univ _)
  refine ⟨U ∩ S,inter_subset_right,?_⟩
  rw [← Measure.restrict_apply hu.measurableSet,← Measure.restrict_apply_univ (μ := μ) S]
  exact ⟨hU,hlt⟩

variable {P : Measure Pt}

lemma signed_singleton [NullSingletonClass P.fst] [NullSingletonClass P.snd]
    {g : ℝ → ℝ} (a : ℝ) : signed P g {a} = 0 := by
  have h₁ : P (Prod.fst ⁻¹' {a}) = 0 := by
    rw [← Measure.fst_apply (measurableSet_singleton a),measure_singleton]
  have h₂ : P (Prod.snd ⁻¹' {a}) = 0 := by
    rw [← Measure.snd_apply (measurableSet_singleton a),measure_singleton]
  have ht (f : Pt → ℝ) (S : Set Pt) (hs : MeasurableSet S) (hz : P S = 0) :
      P.withDensityᵥ f S = 0 := by
    by_cases hi : Integrable f P
    · rw [withDensityᵥ_apply hi hs,Measure.restrict_eq_zero.mpr hz,integral_zero_measure]
    · simp [Measure.withDensityᵥ,hi]
  rw [signed,sub_apply,VectorMeasure.map_apply _ measurable_fst (measurableSet_singleton a),
    VectorMeasure.map_apply _ measurable_snd (measurableSet_singleton a),
    ht _ _ (measurable_fst (measurableSet_singleton a)) h₁,
    ht _ _ (measurable_snd (measurableSet_singleton a)) h₂,sub_zero]

theorem variation_diffuse [NullSingletonClass P.fst] [NullSingletonClass P.snd] :
    NullSingletonClass (rankDerivative P).variation := by
  constructor
  intro a
  rw [VectorMeasure.variation_apply_singleton,rankDerivative_apply]
  simp only [onSet,derivative,neg_apply,signed_singleton,neg_zero]
  exact eNorm_zero

theorem atom_exclusion [IsFiniteMeasure P] {T : Measure Triple} [IsFiniteMeasure T] {B L : ℝ≥0}
    (hp : Planar P) (ho : ∀ᵐ p ∂P, p.1 < p.2) (ht : ∀ᵐ t ∂T, TripleOrder t)
    (h0 : P ≤ B • T.map outerRanks) (h1 : T.map leftRanks ≤ L • P)
    (h2 : T.map rightRanks ≤ L • P) :
    NullSingletonClass P.fst ∧ NullSingletonClass P.snd ∧
    NullSingletonClass (rankDerivative P).variation ∧ NoAtoms (rankDerivative P).variation := by
  have hfst := no_first_atom hp ho ht h0 h1 h2
  have hsnd := no_second_atom hp ho ht h0 h1 h2
  have hρ := variation_diffuse (P := P)
  exact ⟨hfst,hsnd,hρ,noAtoms_real _⟩

end
end BLBC.Sweep
