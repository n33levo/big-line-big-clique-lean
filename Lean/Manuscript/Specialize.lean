import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Basic.Real.Basic

/-! §3.2. Specializations of polynomial rings and simultaneous denominators. -/
namespace BLBC.Manuscript.Reduction
open Classical Module
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2400

def Good (A : Type) [CommRing A] : Prop :=
  ∀ g : A, g ≠ 0 → ∃ (p : ℕ) (_ : p.Prime) (φ : A →+* ZMod p), φ g ≠ 0

lemma integer_point {ι : Type} (g : MvPolynomial ι ℤ) (hg : g ≠ 0) :
    ∃ a : ι → ℤ, MvPolynomial.eval a g ≠ 0 := by
  by_contra! h
  exact hg (MvPolynomial.funext fun a => by rw [h,map_zero])

lemma prime_avoids (z : ℤ) (hz : z ≠ 0) : ∃ p : ℕ, p.Prime ∧ (z : ZMod p) ≠ 0 := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (z.natAbs+1)
  refine ⟨p,hpr,fun h => ?_⟩
  have h' := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h) hz
  rw [Int.natAbs_natCast] at h'
  omega

lemma polynomial_ring (T : Set ℝ) (ht : AlgebraicIndepOn ℤ id T) :
    Good (Algebra.adjoin ℤ T) := by
  have hi : AlgebraicIndependent ℤ ((↑) : T → ℝ) := ht
  have h : Set.range ((↑) : T → ℝ) = T := Subtype.range_coe
  have he : Nonempty (MvPolynomial T ℤ ≃ₐ[ℤ] Algebra.adjoin ℤ T) := by
    have := Nonempty.intro hi.aevalEquiv
    rwa [h] at this
  obtain ⟨e⟩ := he
  intro g hg
  obtain ⟨a,ha⟩ := integer_point (e.symm g) (by simpa using hg)
  obtain ⟨p,hp,hz⟩ := prime_avoids _ ha
  exact ⟨p,hp,(Int.castRingHom (ZMod p)).comp
    ((MvPolynomial.eval a).comp e.symm.toRingEquiv.toRingHom),hz⟩

lemma mod_surj {R : Type} [CommRing R] {p : ℕ} (φ : R →+* ZMod p) :
    Function.Surjective φ := by
  intro x
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  exact ⟨a, map_intCast _ _⟩

lemma denominators {A K : Type} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] (h : Good A)
    {ι : Type} [Finite ι] (z : ι → K) :
    ∃ (R : Subring K) (p : ℕ) (_ : p.Prime) (_ : R →+* ZMod p), ∀ i, z i ∈ R := by
  obtain ⟨g,hg⟩ := IsLocalization.exist_integer_multiples_of_finite A⁰ z
  have hne : (g:A) ≠ 0 := nonZeroDivisors.ne_zero g.property
  obtain ⟨p,hp,φ,hφ⟩ := h _ hne
  let : Fact p.Prime := ⟨hp⟩
  let R := Localization.Away (g:A)
  have hinj := IsFractionRing.injective A K
  have hu : IsUnit (algebraMap A K g) := isUnit_iff_ne_zero.mpr
    (fun e => hne (hinj (e.trans (map_zero _).symm)))
  let f : R →+* K := IsLocalization.Away.lift (g:A) hu
  have hf (a : A) : f (algebraMap A R a) = algebraMap A K a :=
    IsLocalization.Away.lift_eq _ _ _
  have hfi : Function.Injective f := by
    have hi : ∀ y : Submonoid.powers (g:A), IsUnit (algebraMap A K y) := by
      rintro ⟨y,n,rfl⟩
      simpa only [map_pow] using hu.pow n
    change Function.Injective (IsLocalization.lift (S := R) hi)
    exact (IsLocalization.lift_injective_iff hi).mpr fun x y =>
      ⟨fun e => by rw [← hf,← hf,e],fun e => congrArg _ (hinj e)⟩
  let e := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ he => hfi (congrArg Subtype.val he),f.rangeRestrict_surjective⟩
  let ψ : R →+* ZMod p := IsLocalization.Away.lift (g := φ) (g:A) (isUnit_iff_ne_zero.mpr hφ)
  refine ⟨f.range,p,hp,ψ.comp e.symm.toRingHom,?_⟩
  intro i
  obtain ⟨a,ha⟩ := hg i
  change algebraMap A K a = (g:A) • z i at ha
  rw [Algebra.smul_def] at ha
  refine ⟨algebraMap A R a * IsLocalization.Away.invSelf (g:A),?_⟩
  have hi := congrArg f (IsLocalization.Away.mul_invSelf (S := R) (g:A))
  rw [map_mul,hf,map_one] at hi
  rw [map_mul,hf,ha,mul_comm _ (z i),mul_assoc,hi,mul_one]

end
end BLBC.Manuscript.Reduction
