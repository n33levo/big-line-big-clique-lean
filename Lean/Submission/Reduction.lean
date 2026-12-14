import BLBC.Lemma22.FiniteField

/-!
# Submitted version, pages 4 and 5

Lemma 3.2 including the finite set of specified elements. The restriction
and reciprocal argument is the one in the submission. The existence of
the map on the enlarged subring uses the Jacobson property of the integers.
-/
namespace BLBC.Submission

theorem lemma_3_2 (S : Set ℝ) (hS : S.Finite)
    (T : Set (Algebra.adjoin ℤ S)) (hT : T.Finite) (hne : ∀ t ∈ T, t ≠ 0) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (φ : Algebra.adjoin ℤ S →+* F),
      ∀ t ∈ T, φ t ≠ 0 := by
  let U := S ∪ (fun t : Algebra.adjoin ℤ S => (t : ℝ)⁻¹) '' T
  obtain ⟨F, f, hf, ⟨ψ⟩⟩ := Alg.exists_hom_finiteField U (hS.union (hT.image _))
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

end BLBC.Submission
