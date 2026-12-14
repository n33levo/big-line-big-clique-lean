import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Basic.Real.Basic

/-!
# Algebraic input to Lemma 2.2: nonsingular square systems have finitely many real solutions

Let `f : n → ℚ[X_n]` be a square polynomial system.  The real solutions at which the Jacobian is
nonsingular form a **finite** set.

Proof (replacing the manuscript's appeal to the inverse function theorem and dimension theory):
adjoin a variable `u` and the relation `u · det J - 1`.  The quotient
`A = ℚ[X_n, u] / (f, u det J - 1)` has a naive *submersive presentation* of relative dimension `0`,
its Jacobian being `(det J)²`, a unit in `A`.  Hence `A` is étale, hence formally unramified, hence
(Mathlib: `Algebra.FormallyUnramified.finite_of_free`) finite-dimensional over `ℚ`.  Every real
solution gives an algebra map `A → ℝ`, so each coordinate of every solution is a root of the
minimal polynomial over `ℚ` of the corresponding generator of `A`.
-/

namespace BLBC.Alg

open MvPolynomial

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Jacobian matrix `J i j = ∂ f_i / ∂ x_j`. -/
noncomputable def jac (f : n → MvPolynomial n ℚ) : Matrix n n (MvPolynomial n ℚ) :=
  Matrix.of fun i j => pderiv j (f i)

/-- The augmented relations, in the variables `n ⊕ Unit` (the extra variable is `u`). -/
noncomputable def augRel (f : n → MvPolynomial n ℚ) : n ⊕ Unit → MvPolynomial (n ⊕ Unit) ℚ
  | .inl i => rename Sum.inl (f i)
  | .inr _ => X (Sum.inr ()) * rename Sum.inl (jac f).det - 1

/-- The coordinate algebra of the augmented system. -/
abbrev AugAlg (f : n → MvPolynomial n ℚ) :=
  MvPolynomial (n ⊕ Unit) ℚ ⧸ Ideal.span (Set.range (augRel f))

omit [Fintype n] in
lemma pderiv_inr_rename_inl (p : MvPolynomial n ℚ) :
    pderiv (Sum.inr () : n ⊕ Unit) (rename Sum.inl p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a h =>
    simp [Derivation.leibniz, h, pderiv_X]

noncomputable def augPres (f : n → MvPolynomial n ℚ) :
    Algebra.PreSubmersivePresentation ℚ (AugAlg f) (n ⊕ Unit) (n ⊕ Unit) :=
  Algebra.PreSubmersivePresentation.naive (v := augRel f) id Function.injective_id

lemma augPres_jacobiMatrix (f : n → MvPolynomial n ℚ) :
    (augPres f).jacobiMatrix =
      Matrix.fromBlocks ((jac f).transpose.map (rename Sum.inl))
        (Matrix.of fun (i : n) (_ : Unit) =>
          pderiv (Sum.inl i) (X (Sum.inr ()) * rename Sum.inl (jac f).det - 1))
        0 (Matrix.of fun _ _ => rename Sum.inl (jac f).det) := by
  refine Matrix.ext fun i j => ?_
  rcases i with i | i <;> rcases j with j | j
  · simp [augPres, augRel, jac, pderiv_rename Sum.inl_injective]
  · simp [augPres, augRel]
  · cases i; simp [augPres, augRel, pderiv_inr_rename_inl]
  · cases i; simp [augPres, augRel, Derivation.leibniz, pderiv_inr_rename_inl]

lemma augPres_jacobiMatrix_det (f : n → MvPolynomial n ℚ) :
    (augPres f).jacobiMatrix.det = rename Sum.inl (jac f).det * rename Sum.inl (jac f).det := by
  rw [augPres_jacobiMatrix, Matrix.det_fromBlocks_zero₂₁]
  congr 1
  · rw [← AlgHom.coe_toRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      Matrix.det_transpose]
  · simp [Matrix.det_unique]

lemma isUnit_mk_det (f : n → MvPolynomial n ℚ) :
    IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range (augRel f)))
      (rename Sum.inl (jac f).det)) := by
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ (X (Sum.inr ()))) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
  have : augRel f (Sum.inr ()) ∈ Ideal.span (Set.range (augRel f)) :=
    Ideal.subset_span ⟨_, rfl⟩
  simpa [augRel, mul_comm] using this

noncomputable def augSub (f : n → MvPolynomial n ℚ) :
    Algebra.SubmersivePresentation ℚ (AugAlg f) (n ⊕ Unit) (n ⊕ Unit) where
  __ := augPres f
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, augPres_jacobiMatrix_det,
      map_mul]
    have h := isUnit_mk_det f
    exact h.mul h

instance (f : n → MvPolynomial n ℚ) : Algebra.Etale ℚ (AugAlg f) := by
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 ℚ (AugAlg f) :=
    (augSub f).isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  infer_instance

instance (f : n → MvPolynomial n ℚ) : Module.Finite ℚ (AugAlg f) :=
  Algebra.FormallyUnramified.finite_of_free ℚ (AugAlg f)

/-- Evaluation at a real point, extended by `u ↦ (det J)⁻¹`. -/
noncomputable def evalAug (f : n → MvPolynomial n ℚ) (x : n → ℝ) (hx : ∀ i, aeval x (f i) = 0)
    (hdet : aeval x (jac f).det ≠ 0) : AugAlg f →ₐ[ℚ] ℝ :=
  Ideal.Quotient.liftₐ _ (aeval (Sum.elim x fun _ => (aeval x (jac f).det)⁻¹)) <| by
    intro a ha
    have hle : Ideal.span (Set.range (augRel f)) ≤
        RingHom.ker (aeval (R := ℚ) (Sum.elim x fun _ => (aeval x (jac f).det)⁻¹)) := by
      rw [Ideal.span_le]
      rintro _ ⟨i | i, rfl⟩
      · simp [augRel, aeval_rename, hx]
      · simp [augRel, aeval_rename, inv_mul_cancel₀ hdet]
    exact hle ha

lemma evalAug_X (f : n → MvPolynomial n ℚ) (x : n → ℝ) (hx : ∀ i, aeval x (f i) = 0)
    (hdet : aeval x (jac f).det ≠ 0) (j : n) :
    evalAug f x hx hdet (Ideal.Quotient.mk _ (X (Sum.inl j))) = x j := by
  change (aeval (Sum.elim x fun _ => (aeval x (jac f).det)⁻¹)) (X (Sum.inl j)) = x j
  simp

/-- **Finiteness of nonsingular real solutions of a square system over `ℚ`.** -/
theorem finite_nonsingular_solutions (f : n → MvPolynomial n ℚ) :
    {x : n → ℝ | (∀ i, aeval x (f i) = 0) ∧ aeval x (jac f).det ≠ 0}.Finite := by
  let z : n → AugAlg f := fun j => Ideal.Quotient.mk _ (X (Sum.inl j))
  have hint : ∀ j, IsIntegral ℚ (z j) := fun j => Algebra.IsIntegral.isIntegral _
  refine Set.Finite.subset (Set.Finite.pi (t := fun j => (minpoly ℚ (z j)).rootSet ℝ)
    fun j => Polynomial.rootSet_finite _ _) ?_
  rintro x ⟨hx, hdet⟩ j -
  rw [Polynomial.mem_rootSet]
  refine ⟨minpoly.ne_zero (hint j), ?_⟩
  rw [← evalAug_X f x hx hdet j, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

end BLBC.Alg
