import Manuscript.Residue
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! Pages 4 and 5. Work over the field of fractions of ℤ[t], the
rational function field ℚ(t). Adjoin the specified reciprocals first. -/
namespace BLBC.Manuscript.Reduction
open Classical Module
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2400

theorem transcendence (S : Set ℝ) :
    ∃ T ⊆ S, AlgebraicIndepOn ℤ id T ∧ AlgebraicIndepOn ℚ id T ∧
    (∀ u ∈ S, IsAlgebraic (Algebra.adjoin ℤ T) u) := by
  obtain ⟨T,hT⟩ := (AlgebraicIndependent.matroid ℤ ℝ).exists_isBasis S (by simp)
  obtain ⟨hi,hs,ha⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hT
  have ht : AlgebraicIndependent ℤ ((↑) : T → ℝ) := hi
  let : Algebra.IsAlgebraic ℤ ℚ :=
    ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ ℚ).mpr (IsAlgebraic.of_finite ℚ x)⟩
  exact ⟨T,hs,hi,ht.extendScalars _,ha⟩

theorem restrict_ring {A F : Type} [CommRing A] [Field F] (f : A →+* ℝ)
    (hf : Function.Injective f) (φ : A →+* F) {S : Set ℝ}
    (h : ∀ x ∈ S, ∃ a, f a = x) : Nonempty (Algebra.adjoin ℤ S →+* F) := by
  let e := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ he => hf (congrArg Subtype.val he),f.rangeRestrict_surjective⟩
  have hs : (Algebra.adjoin ℤ S).toSubring ≤ f.range := by
    rw [Algebra.adjoin_int]
    exact Subring.closure_le.mpr (show S ⊆ f.range from fun x hx => h x hx)
  exact ⟨φ.comp (e.symm.toRingHom.comp (Subring.inclusion hs))⟩

lemma free_order {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] (hA : Good A) {E ι σ : Type} [Field E] [Algebra K E]
    [Fintype ι] [Finite σ] (b : Basis ι K E) (i₀ : ι) (hone : b i₀ = 1) (s : σ → E) :
    ∃ (O : Subring E) (F : Type) (_ : Field F) (_ : Finite F) (_ : O →+* F),
      ∀ j, s j ∈ O := by
  let z (x : (σ ⊕ (ι × ι)) × ι) : K :=
    b.repr (Sum.elim s (fun ij => b ij.1 * b ij.2) x.1) x.2
  obtain ⟨R,p,hp,φ,h⟩ := denominators hA z
  let : Fact p.Prime := ⟨hp⟩
  have hm (i j k) : b.repr (b i*b j) k ∈ R := h (.inr (i,j),k)
  obtain ⟨F,hF,hf,⟨ψ⟩⟩ := quotient_field hone hm φ
  exact ⟨order b R i₀ hone hm,F,hF,hf,ψ,fun j k => h (.inl j,k)⟩

theorem specialize (S : Set ℝ) (hS : S.Finite) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nonempty (Algebra.adjoin ℤ S →+* F) := by
  obtain ⟨T,_,hi,_,ha⟩ := transcendence S
  let A := Algebra.adjoin ℤ T
  let K := FractionRing A
  let : Algebra K ℝ := FractionRing.liftAlgebra A ℝ
  let : IsScalarTower A K ℝ := FractionRing.isScalarTower_liftAlgebra A ℝ
  let : Finite S := hS
  let E := IntermediateField.adjoin K S
  have he (x : ℝ) (hx : x ∈ S) : IsIntegral K x :=
    ((ha x hx).extendScalars (IsFractionRing.injective A K)).isIntegral
  let : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin he
  have h₁ : LinearIndepOn K id ({1} : Set E) :=
    (linearIndepOn_singleton_iff _).mpr one_ne_zero
  let b := Basis.extend h₁
  let i₀ : h₁.extend (Set.subset_univ _) := ⟨1,h₁.subset_extend _ (Set.mem_singleton _)⟩
  have hone : b i₀ = 1 := Basis.extend_apply_self _ _
  let := FiniteDimensional.fintypeBasisIndex b
  let s : S → E := fun x => ⟨x,IntermediateField.subset_adjoin K S x.property⟩
  obtain ⟨O,F,hF,hf,φ,h⟩ := free_order (polynomial_ring T hi) b i₀ hone s
  let f := E.val.toRingHom.comp O.subtype
  have hfi : Function.Injective f := fun _ _ h' => Subtype.ext (Subtype.ext h')
  refine ⟨F,hF,hf,restrict_ring f hfi φ ?_⟩
  exact fun x hx => ⟨⟨s ⟨x,hx⟩,h ⟨x,hx⟩⟩,rfl⟩

theorem lemma_3_2 (S : Set ℝ) (hS : S.Finite)
    (T : Set (Algebra.adjoin ℤ S)) (hT : T.Finite) (hne : ∀ t ∈ T, t ≠ 0) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (φ : Algebra.adjoin ℤ S →+* F),
      ∀ t ∈ T, φ t ≠ 0 := by
  let U := S ∪ (fun t : Algebra.adjoin ℤ S => (t : ℝ)⁻¹) '' T
  obtain ⟨F, f, hf, ⟨ψ⟩⟩ := specialize U (hS.union (hT.image _))
  let i : Algebra.adjoin ℤ S →ₐ[ℤ] Algebra.adjoin ℤ U :=
    Subalgebra.inclusion (Algebra.adjoin_mono Set.subset_union_left)
  refine ⟨F, f, hf, ψ.comp i.toRingHom, fun t ht => ?_⟩
  let u : Algebra.adjoin ℤ U :=
    ⟨(t : ℝ)⁻¹, Algebra.subset_adjoin (show (t : ℝ)⁻¹ ∈ U from Or.inr ⟨t, ht, rfl⟩)⟩
  have he : i t * u = 1 := by
    apply Subtype.ext
    exact mul_inv_cancel₀ (show (t : ℝ) ≠ 0 from fun h => hne t ht (Subtype.ext h))
  change ψ (i t) ≠ 0
  intro h
  have := congrArg ψ he
  rw [map_mul, h, zero_mul, map_one] at this
  exact zero_ne_one this


end
end BLBC.Manuscript.Reduction
