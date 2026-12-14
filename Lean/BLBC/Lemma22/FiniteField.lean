import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Basic.Real.Basic

/-!
# A finite residue field for a finitely generated subring of `ℝ`

This replaces the manuscript's "number field `K`, ring of integers, and a prime ideal of good
reduction".  For a finite set `T ⊆ ℝ`, the ring `ℤ[T] ⊆ ℝ` is a finitely generated `ℤ`-algebra;
by Zariski's lemma over the Jacobson ring `ℤ` (Mathlib: `finite_of_finite_type_of_isJacobsonRing`)
each residue field at a maximal ideal is a finitely generated `ℤ`-module, and being a field it is
torsion, hence finite.

`IsJacobsonRing ℤ` is not in Mathlib; we prove it here.
-/

namespace BLBC.Alg

/-- `ℤ` is a Jacobson ring: the zero ideal is the intersection of the maximal ideals. -/
instance isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases hbot : P = ⊥
  · subst hbot
    refine le_antisymm (fun x hx => ?_) Ideal.le_jacobson
    rw [Ideal.mem_jacobson_iff] at hx
    obtain ⟨z, hz⟩ := hx x
    rw [Ideal.mem_bot] at hz ⊢
    have h1 : z * (x * x + 1) = 1 := by linarith
    have h2 := Int.eq_one_or_neg_one_of_mul_eq_one' h1
    rcases h2 with ⟨-, h⟩ | ⟨-, h⟩
    · nlinarith
    · nlinarith
  · have : P.IsMaximal := IsPrime.to_maximal_ideal hbot
    exact Ideal.jacobson_eq_self_of_isMaximal

/-- A field that is a finitely generated `ℤ`-module is finite. -/
theorem finite_of_field_of_moduleFinite (F : Type*) [Field F] [Module.Finite ℤ F] : Finite F := by
  have hint : (algebraMap ℤ F).IsIntegral := by
    have : Algebra.IsIntegral ℤ F := Algebra.IsIntegral.of_finite ℤ F
    exact Algebra.IsIntegral.isIntegral
  have hmax := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap ℤ F) hint ⊥
  have hne : (⊥ : Ideal F).comap (algebraMap ℤ F) ≠ ⊥ := by
    intro h
    rw [h] at hmax
    have := (Ring.isField_iff_maximal_bot (R := ℤ)).2 hmax
    exact Int.not_isField this
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [Ideal.mem_comap, Ideal.mem_bot] at hp
  apply Module.finite_of_fg_torsion
  intro x
  refine ⟨⟨p, mem_nonZeroDivisors_of_ne_zero hp0⟩, ?_⟩
  show p • x = 0
  rw [zsmul_eq_mul]
  simp only [algebraMap_int_eq, eq_intCast] at hp
  rw [hp, zero_mul]

/-- **Finite reduction.**  For a finite set `T` of reals there is a ring homomorphism from the
subring `ℤ[T]` of `ℝ` to a finite field. -/
theorem exists_hom_finiteField (T : Set ℝ) (hT : T.Finite) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nonempty (Algebra.adjoin ℤ T →+* F) := by
  have : Algebra.FiniteType ℤ (Algebra.adjoin ℤ T) := Algebra.FiniteType.adjoin_of_finite hT
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Algebra.adjoin ℤ T)
  let := Ideal.Quotient.field m
  have : Module.Finite ℤ (Algebra.adjoin ℤ T ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing ℤ _
  exact ⟨_, inferInstance, finite_of_field_of_moduleFinite _, ⟨Ideal.Quotient.mk m⟩⟩

end BLBC.Alg
