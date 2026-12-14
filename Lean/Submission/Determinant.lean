import BLBC.Lemma22.Normalize
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Submitted version, page 5, Lemma 3.3

The polynomial in X with polynomial coefficients in Y is evaluated first at
Y = a and then at X = b. Each coordinate is changed once. This gives the
divided-difference matrix, including its value on the diagonal.
-/
noncomputable section
namespace BLBC.Submission
open MvPolynomial
variable {n : Type} [DecidableEq n] {K : Type} [CommRing K] [Algebra K ℝ]

abbrev XY (n : Type) := MvPolynomial n (MvPolynomial n ℝ)

def atPair (x y : n → ℝ) : XY n →+* ℝ :=
  (eval x).comp (MvPolynomial.map (eval y))

private def hybrid (s : Finset n) (x y : n → ℝ) (i : n) :=
  if i ∈ s then x i else y i

private def coord (s : Finset n) (i : n) : XY n :=
  if i ∈ s then X i else C (X i)

private lemma at_coord (s : Finset n) (x y : n → ℝ) (i : n) :
    atPair x y (coord s i) = hybrid s x y i := by
  by_cases h : i ∈ s <;> simp [h, coord, hybrid, atPair]

private def plug (s : Finset n) : MvPolynomial n K →+* XY n :=
  eval₂Hom (C.comp (C.comp (algebraMap K ℝ))) (coord s)

private lemma at_plug (s : Finset n) (x y : n → ℝ) (p : MvPolynomial n K) :
    atPair x y (plug s p) = aeval (hybrid s x y) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [plug, atPair]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, aeval_X]
    simp [plug, at_coord]

private lemma one_step (s : Finset n) (j : n) (hj : j ∉ s) (p : MvPolynomial n K) :
    ∃ b : XY n, (∀ x y, aeval (hybrid (insert j s) x y) p - aeval (hybrid s x y) p =
      atPair x y b * (x j - y j)) ∧ (∀ y, atPair y y b = aeval y (pderiv j p)) := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨b,hb,db⟩ := hp
    obtain ⟨c,hc,dc⟩ := hq
    refine ⟨b+c, fun x y => ?_, fun y => ?_⟩
    · rw [map_add, map_add, map_add, add_mul, ← hb, ← hc]
      ring
    · rw [map_add, db, dc, map_add, map_add]
  | mul_X p i hp =>
    obtain ⟨b,hb,db⟩ := hp
    refine ⟨b * coord (insert j s) i + if i = j then plug s p else 0, fun x y => ?_, fun y => ?_⟩
    · rw [map_mul, map_mul, aeval_X, aeval_X, map_add, map_mul, at_coord, add_mul,
        mul_right_comm _ (hybrid _ _ _ _), ← hb]
      by_cases hi : i = j
      · subst i
        rw [ite_eq_left rfl, at_plug]
        simp only [hybrid, Finset.mem_insert, true_or, ↓reduceIte, hj]
        ring
      · rw [ite_eq_right hi, map_zero]
        simp only [hybrid, Finset.mem_insert, hi, false_or]
        ring
    · have e : ∀ t : Finset n, hybrid t y y = y := by
        intro t
        funext k
        simp [hybrid]
      rw [map_add, map_mul, db, at_coord, e, pderiv_mul, map_add, map_mul, aeval_X,
        map_mul, pderiv_X]
      by_cases hi : i = j
      · subst i
        simp [at_plug, e]
      · simp [hi, Pi.single_eq_of_ne]

/-- Telescoping over any subset of coordinates, changing them from Y to X. -/
private lemma telescope (p : MvPolynomial n K) (s : Finset n) :
    ∃ b : n → XY n, (∀ x y, aeval (hybrid s x y) p - aeval y p =
        ∑ j ∈ s, atPair x y (b j) * (x j - y j)) ∧
        (∀ j ∈ s, ∀ y, atPair y y (b j) = aeval y (pderiv j p)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun x y => ?_, by simp⟩
    have : hybrid ∅ x y = y := by funext i; simp [hybrid]
    simp [this]
  | @insert j s hj ih =>
    obtain ⟨b, hb, db⟩ := ih
    obtain ⟨c, hc, dc⟩ := one_step s j hj p
    refine ⟨fun i => if i = j then c else b i, fun x y => ?_, fun i hi y => ?_⟩
    · simp only [Finset.sum_insert hj, ↓reduceIte]
      rw [← hc,
        ← sub_add_sub_cancel (aeval (hybrid (insert j s) x y) p) (aeval (hybrid s x y) p)
          (aeval y p), hb]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (show i ≠ j from fun h => hj (h ▸ hi))]
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa using dc y
      · simp [show i ≠ j from fun h => hj (h ▸ hi), db i hi]

variable [Fintype n]

/-- The matrix identity on page 5, with no division by zero on the diagonal. -/
theorem difference_matrix (f : n → MvPolynomial n K) :
    ∃ B : Matrix n n (XY n),
      (∀ x y, ((atPair x y).mapMatrix B).mulVec (x - y) =
        fun i => aeval x (f i) - aeval y (f i)) ∧
      (∀ y, (atPair y y).mapMatrix B =
        (aeval y).mapMatrix (Matrix.of fun i j => pderiv j (f i))) := by
  choose b hb db using fun i => telescope (f i) Finset.univ
  refine ⟨Matrix.of b, fun x y => ?_, fun y => ?_⟩
  · have h : hybrid Finset.univ x y = x := by funext i; simp [hybrid]
    funext i
    have e := hb i x y
    rw [h] at e
    exact e.symm
  · exact Matrix.ext fun i j => db i j (Finset.mem_univ _) y

/-- The determinants at distinct nonsingular roots are linearly independent
in a fixed space of polynomials of bounded total degree. -/
theorem finite_simple_zeros (f : n → MvPolynomial n K) :
    {x : n → ℝ | (∀ i, aeval x (f i) = 0) ∧
      aeval x (Matrix.of fun i j => pderiv j (f i)).det ≠ 0}.Finite := by
  classical
  obtain ⟨B, hB, diag⟩ := difference_matrix f
  let Z := {x : n → ℝ | (∀ i, aeval x (f i) = 0) ∧
      aeval x (Matrix.of fun i j => pderiv j (f i)).det ≠ 0}
  let g (a : Z) := MvPolynomial.map (eval a.val) B.det
  have on_diag (a : Z) : eval a.val (g a) ≠ 0 := by
    change atPair a.val a.val B.det ≠ 0
    rw [RingHom.map_det, diag, ← AlgHom.map_det]
    exact a.property.2
  have off_diag (a b : Z) (h : a ≠ b) : eval b.val (g a) = 0 := by
    change atPair b.val a.val B.det = 0
    rw [RingHom.map_det]
    by_contra hd
    apply h
    apply Subtype.ext
    symm
    apply sub_eq_zero.mp
    apply Matrix.eq_zero_of_mulVec_eq_zero hd
    rw [hB]
    funext i
    simp [a.property.1, b.property.1]
  have li : LinearIndependent ℝ g := by
    refine linearIndependent_iff'.mpr ?_
    intro s c hc b hb
    have he := congrArg (aeval (R := ℝ) b.val) hc
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem b hb] at he
    · rw [map_smul, smul_eq_mul, aeval_eq_eval] at he
      exact (mul_eq_zero.mp he).resolve_right (on_diag b)
    · intro a _ hab
      rw [map_smul, aeval_eq_eval, off_diag a b hab, smul_zero]
  let V := restrictTotalDegree n ℝ B.det.totalDegree
  have hg (a : Z) : g a ∈ V := by
    apply (mem_restrictTotalDegree _ _ _).mpr
    exact Finset.sup_mono (support_map_subset _ _)
  let v (a : Z) : V := ⟨g a, hg a⟩
  have hv : LinearIndependent ℝ v := LinearIndependent.of_comp V.subtype li
  exact hv.finite

/-- Application to the original chart systems, independent of the étale proof. -/
theorem finite_normalized (k : ℕ) :
    {N : Lab k → V3 | ∃ c : LabCfg k, Rigid c.img ∧ c.N = N}.Finite := by
  classical
  have hs (ch : Fin k → Fin 3) (e : Var k → Trip k) : (solSet ch e).Finite :=
    finite_simple_zeros (fun i => eqn ch (e i))
  have hfin : (⋃ (p : (Fin k → Fin 3) × (Var k → Trip k)), (VR p.1) '' solSet p.1 p.2).Finite :=
    Set.finite_iUnion fun p => (hs p.1 p.2).image _
  refine hfin.subset ?_
  rintro N ⟨c, hrig, rfl⟩
  obtain ⟨e, he⟩ := c.exists_solSet hrig
  exact Set.mem_iUnion.2 ⟨(c.ch, e), c.y, he, c.VR_eq_N⟩

end BLBC.Submission
