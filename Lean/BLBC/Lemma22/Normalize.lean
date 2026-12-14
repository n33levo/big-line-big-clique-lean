import BLBC.Lemma22.Algebra
import BLBC.Lemma22.Projective
import BLBC.Lemma22.LinAlg

/-!
# Normalized configurations and the incidence system (Lemma 2.2, steps 2–4)

A *labelled configuration* has four frame labels `Fin 4` and `k` further labels.  It is
normalized by the canonical projective map `M` taking its frame to the standard frame, followed
by chart normalization `cn`.  In the chart chosen for each point, the collinearities become
polynomial equations over `ℚ` in the `2k` chart coordinates.

Main results:

* `LabCfg.kernel_trivial` — **rigidity implies that the linearized incidence system has trivial
  kernel** (the paper: "A vector in the kernel would give … a motion vanishing on the frame. By
  rigidity it is projective, and a matrix having the three coordinate vectors and their sum as
  eigenvectors is scalar");
* `finite_normalized` — **only finitely many normalized tuples arise from rigid labelled
  configurations** with `k + 4` points.
-/

namespace BLBC

open MvPolynomial Matrix

/-! ### Charts -/

/-- A point in the chart `ch` (the entry `o` is placed in slot `ch`). -/
def chartVec {R : Type*} [CommRing R] (o : R) (ch : Fin 3) (y : Fin 2 → R) : Fin 3 → R :=
  ![![o, y 0, y 1], ![y 0, o, y 1], ![y 0, y 1, o]] ch

/-- The two chart coordinates of `v` in the chart `ch`. -/
def chartCoord (ch : Fin 3) (v : V3) : Fin 2 → ℝ := ![![v 1, v 2], ![v 0, v 2], ![v 0, v 1]] ch

lemma chartVec_chartCoord (ch : Fin 3) (v : V3) (h : v ch = 1) :
    chartVec 1 ch (chartCoord ch v) = v := by
  fin_cases ch <;> ext i <;> fin_cases i <;> simp_all [chartVec, chartCoord]

lemma chartVec_apply_self {R : Type*} [CommRing R] (o : R) (ch : Fin 3) (y : Fin 2 → R) :
    chartVec o ch y ch = o := by
  fin_cases ch <;> simp [chartVec]

lemma eq_zero_of_chartVec_zero (ch : Fin 3) (y : Fin 2 → ℝ) (h : chartVec 0 ch y = 0) : y = 0 := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  ext t; fin_cases t <;> fin_cases ch <;> simp_all [chartVec]

lemma map_chartVec {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (o : R) (ch : Fin 3)
    (y : Fin 2 → R) : (fun i => f (chartVec o ch y i)) = chartVec (f o) ch (fun t => f (y t)) := by
  ext i; fin_cases ch <;> fin_cases i <;> simp [chartVec]

lemma map_det3 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b c : Fin 3 → R) :
    f (det3 a b c) = det3 (fun i => f (a i)) (fun i => f (b i)) (fun i => f (c i)) := by
  simp [det3]

/-! ### Labelled configurations -/

abbrev Lab (k : ℕ) := Fin 4 ⊕ Fin k

abbrev Var (k : ℕ) := Fin k × Fin 2

/-- A labelled configuration whose first four labels form a projective frame. -/
structure LabCfg (k : ℕ) where
  pt : Lab k → Pt
  inj : Function.Injective pt
  frame : IsFrame fun q => hom (pt (Sum.inl q))

namespace LabCfg

variable {k : ℕ} (c : LabCfg k)

/-- The canonical normalizing matrix. -/
noncomputable def M : Matrix (Fin 3) (Fin 3) ℝ := frameMat fun q => hom (c.pt (Sum.inl q))

/-- The normalized tuple. -/
noncomputable def N (l : Lab k) : V3 := cn (c.M *ᵥ hom (c.pt l))

/-- The underlying point set. -/
noncomputable def img : Finset Pt := Finset.univ.image c.pt

/-- The chart of each nonframe point. -/
noncomputable def ch (j : Fin k) : Fin 3 := chartIdx (c.M *ᵥ hom (c.pt (Sum.inr j)))

/-- The chart coordinates of the normalized tuple. -/
noncomputable def y (v : Var k) : ℝ := chartCoord (c.ch v.1) (c.N (Sum.inr v.1)) v.2

lemma isUnit_M : IsUnit c.M.det := isUnit_frameMat_det c.frame

lemma M_mulVec_ne_zero (p : Pt) : c.M *ᵥ hom p ≠ 0 := by
  intro h
  have hinj := (Matrix.mulVec_injective_iff_isUnit (A := c.M)).2
    ((Matrix.isUnit_iff_isUnit_det _).2 c.isUnit_M)
  exact hom_ne_zero p (hinj (h.trans (Matrix.mulVec_zero _).symm))

lemma N_eq_smul (l : Lab k) : ∃ r : ℝ, r ≠ 0 ∧ c.N l = r • (c.M *ᵥ hom (c.pt l)) :=
  cn_eq_smul (c.M_mulVec_ne_zero _)

lemma N_inl (q : Fin 4) : c.N (Sum.inl q) = E q := by
  obtain ⟨r, hr, h⟩ := frameMat_mulVec c.frame q
  rw [N, M, h, cn_smul hr, cn_E]

lemma N_inr_ch (j : Fin k) : c.N (Sum.inr j) (c.ch j) = 1 :=
  cn_chartIdx (c.M_mulVec_ne_zero _)

end LabCfg

/-! ### The polynomial incidence system of a pattern -/

/-- The standard frame over any ring. -/
def Eg (R : Type*) [CommRing R] : Fin 4 → Fin 3 → R :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]]

variable {k : ℕ}

/-- Polynomial homogeneous coordinates of all labels, for a chart pattern `ch`. -/
noncomputable def VP (ch : Fin k → Fin 3) : Lab k → Fin 3 → MvPolynomial (Var k) ℚ
  | .inl q => Eg _ q
  | .inr j => chartVec 1 (ch j) (fun t => X (j, t))

/-- Their values at a real point `y`. -/
noncomputable def VR (ch : Fin k → Fin 3) (y : Var k → ℝ) : Lab k → V3
  | .inl q => E q
  | .inr j => chartVec 1 (ch j) (fun t => y (j, t))

/-- The velocity vectors attached to a tangent vector `δ`. -/
noncomputable def dV (ch : Fin k → Fin 3) (δ : Var k → ℝ) : Lab k → V3
  | .inl _ => 0
  | .inr j => chartVec 0 (ch j) (fun t => δ (j, t))

/-- The incidence equation of a triple of labels. -/
noncomputable def eqn (ch : Fin k → Fin 3) (t : Lab k × Lab k × Lab k) : MvPolynomial (Var k) ℚ :=
  det3 (VP ch t.1) (VP ch t.2.1) (VP ch t.2.2)

lemma aeval_VP (ch : Fin k → Fin 3) (y : Var k → ℝ) (l : Lab k) :
    (fun i => aeval y (VP ch l i)) = VR ch y l := by
  ext i
  rcases l with q | j
  · fin_cases q <;> fin_cases i <;> simp [VP, VR, Eg, E]
  · simp only [VP, VR]
    generalize ch j = c
    fin_cases c <;> fin_cases i <;> simp [chartVec]

lemma aeval_eqn (ch : Fin k → Fin 3) (y : Var k → ℝ) (t : Lab k × Lab k × Lab k) :
    aeval y (eqn ch t) = det3 (VR ch y t.1) (VR ch y t.2.1) (VR ch y t.2.2) := by
  rw [eqn, ← aeval_VP, ← aeval_VP, ← aeval_VP]
  exact map_det3 (aeval y : MvPolynomial (Var k) ℚ →ₐ[ℚ] ℝ).toRingHom _ _ _

/-! ### Linearization -/

/-- The directional derivative of a polynomial at `y` in direction `δ`. -/
noncomputable def lin (y δ : Var k → ℝ) (f : MvPolynomial (Var k) ℚ) : ℝ :=
  ∑ v, aeval y (pderiv v f) * δ v

lemma lin_add (y δ : Var k → ℝ) (f g : MvPolynomial (Var k) ℚ) :
    lin y δ (f + g) = lin y δ f + lin y δ g := by
  simp [lin, add_mul, Finset.sum_add_distrib]

lemma lin_sub (y δ : Var k → ℝ) (f g : MvPolynomial (Var k) ℚ) :
    lin y δ (f - g) = lin y δ f - lin y δ g := by
  simp [lin, sub_mul, Finset.sum_sub_distrib]

lemma lin_mul (y δ : Var k → ℝ) (f g : MvPolynomial (Var k) ℚ) :
    lin y δ (f * g) = lin y δ f * aeval y g + aeval y f * lin y δ g := by
  simp only [lin, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

lemma lin_C (y δ : Var k → ℝ) (r : ℚ) : lin y δ (C r) = 0 := by simp [lin]

lemma lin_one (y δ : Var k → ℝ) : lin y δ 1 = 0 := by simpa using lin_C y δ 1

lemma lin_zero (y δ : Var k → ℝ) : lin y δ 0 = 0 := by simp [lin]

lemma lin_X (y δ : Var k → ℝ) (w : Var k) : lin y δ (X w) = δ w := by
  classical
  simp [lin, pderiv_X, Pi.single_apply]

lemma lin_det3 (y δ : Var k → ℝ) (a b c : Fin 3 → MvPolynomial (Var k) ℚ) :
    lin y δ (det3 a b c) =
      det3 (fun i => lin y δ (a i)) (fun i => aeval y (b i)) (fun i => aeval y (c i)) +
      det3 (fun i => aeval y (a i)) (fun i => lin y δ (b i)) (fun i => aeval y (c i)) +
      det3 (fun i => aeval y (a i)) (fun i => aeval y (b i)) (fun i => lin y δ (c i)) := by
  simp only [det3, lin_add, lin_sub, lin_mul, map_sub, map_mul]
  ring

lemma lin_VP (ch : Fin k → Fin 3) (y δ : Var k → ℝ) (l : Lab k) :
    (fun i => lin y δ (VP ch l i)) = dV ch δ l := by
  ext i
  rcases l with q | j
  · fin_cases q <;> fin_cases i <;> simp [VP, dV, Eg, lin_one, lin_zero]
  · simp only [VP, dV]
    generalize ch j = c
    fin_cases c <;> fin_cases i <;> simp [chartVec, lin_one, lin_X]

namespace LabCfg

variable (c : LabCfg k)

lemma VR_eq_N : VR c.ch c.y = c.N := by
  funext l
  rcases l with q | j
  · simp [VR, c.N_inl]
  · exact chartVec_chartCoord _ _ (c.N_inr_ch j)

/-- **Rigidity implies that the linearized incidence system has trivial kernel.** -/
theorem kernel_trivial (hrig : Rigid c.img) (δ : Var k → ℝ)
    (hδ : ∀ a b s : Lab k, c.pt s ∈ openSegment ℝ (c.pt a) (c.pt b) →
      lin c.y δ (eqn c.ch (a, b, s)) = 0) : δ = 0 := by
  classical
  set D := dV c.ch δ with hD
  have hlin : ∀ a b s, c.pt s ∈ openSegment ℝ (c.pt a) (c.pt b) →
      det3 (D a) (c.N b) (c.N s) + det3 (c.N a) (D b) (c.N s) + det3 (c.N a) (c.N b) (D s) = 0 := by
    intro a b s h
    have := hδ a b s h
    rw [eqn, lin_det3, lin_VP, lin_VP, lin_VP, aeval_VP, aeval_VP, aeval_VP, c.VR_eq_N] at this
    exact this
  choose r hr0 hr using c.N_eq_smul
  set Mi := c.M⁻¹
  have hMMi : c.M * Mi = 1 := Matrix.mul_nonsing_inv _ c.isUnit_M
  have hMiM : Mi * c.M = 1 := Matrix.nonsing_inv_mul _ c.isUnit_M
  let U : Lab k → V3 := fun l => (r l)⁻¹ • (Mi *ᵥ D l)
  have hDU : ∀ l, D l = r l • (c.M *ᵥ U l) := by
    intro l
    simp only [U, mulVec_smul, mulVec_mulVec, hMMi, one_mulVec, smul_smul,
      mul_inv_cancel₀ (hr0 l), one_smul]
  -- the homogeneous linearized equations
  have hhom : ∀ a b s, c.pt s ∈ openSegment ℝ (c.pt a) (c.pt b) →
      det3 (U a) (hom (c.pt b)) (hom (c.pt s)) + det3 (hom (c.pt a)) (U b) (hom (c.pt s)) +
        det3 (hom (c.pt a)) (hom (c.pt b)) (U s) = 0 := by
    intro a b s h
    have := hlin a b s h
    rw [hDU a, hDU b, hDU s, hr a, hr b, hr s] at this
    simp only [det3_smul, det3_mulVec] at this
    have h' : (r a * r b * r s * c.M.det) * (det3 (U a) (hom (c.pt b)) (hom (c.pt s)) +
        det3 (hom (c.pt a)) (U b) (hom (c.pt s)) +
        det3 (hom (c.pt a)) (hom (c.pt b)) (U s)) = 0 := by linear_combination this
    rcases mul_eq_zero.1 h' with h0 | h0
    · exfalso
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hr0 a) (hr0 b)) (hr0 s))
        (isUnit_iff_ne_zero.1 c.isUnit_M) h0
    · exact h0
  -- the affine motion
  let wl : Lab k → Pt := fun l => (U l 0 - U l 2 * (c.pt l).1, U l 1 - U l 2 * (c.pt l).2)
  let w : Pt → Pt := fun p => if h : ∃ l, c.pt l = p then wl h.choose else 0
  have hw : ∀ l, w (c.pt l) = wl l := by
    intro l
    have h : ∃ l', c.pt l' = c.pt l := ⟨l, rfl⟩
    simp only [w]
    rw [dite_eq_left_of_eq_true (eq_true h), c.inj (of_eq_true (eq_true h)).choose_spec]
  have hmot : IsMotion c.img w := by
    intro i hi j hj s hs θ hθ0 hθ1 hseq
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨s', -, rfl⟩ := Finset.mem_image.1 hs
    have hseg : c.pt s' ∈ openSegment ℝ (c.pt a) (c.pt b) :=
      mem_openSegment_iff'.2 ⟨θ, hθ0, hθ1, hseq⟩
    have := hhom a b s' hseg
    rw [hw, hw, hw]
    simp only [wl, det2, det3, hom] at this ⊢
    rw [hseq] at this ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_sub, Prod.snd_sub, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this ⊢
    linear_combination this
  obtain ⟨d₁, d₂, a₁₁, a₁₂, a₂₁, a₂₂, e₁, e₂, hproj⟩ := hrig w hmot
  let B : Matrix (Fin 3) (Fin 3) ℝ := !![a₁₁, a₁₂, d₁; a₂₁, a₂₂, d₂; -e₁, -e₂, 0]
  let μ : Lab k → ℝ := fun l => U l 2 + e₁ * (c.pt l).1 + e₂ * (c.pt l).2
  have hUB : ∀ l, U l = B *ᵥ hom (c.pt l) + μ l • hom (c.pt l) := by
    intro l
    have hp := hproj (c.pt l) (Finset.mem_image_of_mem _ (Finset.mem_univ l))
    rw [hw] at hp
    simp only [wl, projField, Prod.mk.injEq] at hp
    obtain ⟨hp1, hp2⟩ := hp
    ext i
    fin_cases i <;> simp [B, μ, hom] <;> linarith
  set C := c.M * B * Mi
  have hDC : ∀ l, D l = C *ᵥ c.N l + μ l • c.N l := by
    intro l
    rw [hDU, hUB, hr]
    simp only [C, mulVec_add, mulVec_smul, mulVec_mulVec, Matrix.mul_assoc, hMiM, Matrix.mul_one,
      smul_add, smul_smul, mul_comm (r l) (μ l)]
  have hfix : ∀ q : Fin 4, C *ᵥ E q = (-μ (Sum.inl q)) • E q := by
    intro q
    have := hDC (Sum.inl q)
    rw [c.N_inl] at this
    have h0 : D (Sum.inl q) = 0 := rfl
    rw [h0] at this
    rw [neg_smul, eq_neg_iff_add_eq_zero]
    exact this.symm
  have hC := eq_smul_one_of_fix_E C _ hfix
  funext v
  obtain ⟨j, t⟩ := v
  have hDj := hDC (Sum.inr j)
  rw [hC, smul_mulVec, one_mulVec, ← add_smul] at hDj
  have hch := congrFun hDj (c.ch j)
  have hD0 : D (Sum.inr j) (c.ch j) = 0 := by
    simp only [hD, dV]; exact chartVec_apply_self _ _ _
  rw [hD0, Pi.smul_apply, c.N_inr_ch, smul_eq_mul, mul_one] at hch
  rw [← hch, zero_smul] at hDj
  have hDj' : chartVec 0 (c.ch j) (fun t => δ (j, t)) = 0 := hDj
  have := eq_zero_of_chartVec_zero _ _ hDj'
  exact congrFun this t

lemma eqn_vanishes (a b s : Lab k) (h : c.pt s ∈ openSegment ℝ (c.pt a) (c.pt b)) :
    aeval c.y (eqn c.ch (a, b, s)) = 0 := by
  rw [aeval_eqn, c.VR_eq_N]
  obtain ⟨ra, -, ha⟩ := c.N_eq_smul a
  obtain ⟨rb, -, hb⟩ := c.N_eq_smul b
  obtain ⟨rs, -, hs⟩ := c.N_eq_smul s
  simp only [ha, hb, hs, det3_smul, det3_mulVec, det3_hom, det2_of_mem_openSegment h, mul_zero]

end LabCfg

abbrev Trip (k : ℕ) := Lab k × Lab k × Lab k

/-- The real solutions of the square subsystem selected by `e`, in the charts `ch`, at which its
Jacobian is nonsingular. -/
def solSet (ch : Fin k → Fin 3) (e : Var k → Trip k) : Set (Var k → ℝ) :=
  {x | (∀ i, aeval x ((fun v => eqn ch (e v)) i) = 0) ∧
    aeval x (Alg.jac fun v => eqn ch (e v)).det ≠ 0}

lemma solSet_finite (ch : Fin k → Fin 3) (e : Var k → Trip k) : (solSet ch e).Finite :=
  Alg.finite_nonsingular_solutions _

namespace LabCfg

variable (c : LabCfg k)

/-- **Rigidity yields a nonsingular square subsystem.**  The chart coordinates of a rigid
normalized configuration are a nonsingular solution of some square subsystem. -/
theorem exists_solSet (hrig : Rigid c.img) : ∃ e : Var k → Trip k, c.y ∈ solSet c.ch e := by
  classical
  let τ : Trip k → Prop := fun t => c.pt t.2.2 ∈ openSegment ℝ (c.pt t.1) (c.pt t.2.1)
  let J : Matrix (Trip k) (Var k) ℝ := fun t v =>
    if τ t then aeval c.y (pderiv v (eqn c.ch t)) else 0
  have hJ : ∀ δ : Var k → ℝ, J *ᵥ δ = 0 → δ = 0 := by
    intro δ hδ
    refine c.kernel_trivial hrig δ fun a b s h => ?_
    have := congrFun hδ (a, b, s)
    simpa [J, τ, h, mulVec, dotProduct, lin] using this
  obtain ⟨e, he⟩ := exists_square_submatrix J hJ
  have hτ : ∀ v, τ (e v) := by
    intro v
    by_contra hv
    apply he
    apply Matrix.det_eq_zero_of_row_eq_zero v
    intro j
    show (if τ (e v) then _ else _) = 0
    simp only [hv, ite_false]
  refine ⟨e, fun i => ?_, ?_⟩
  · exact c.eqn_vanishes (e i).1 (e i).2.1 (e i).2.2 (hτ i)
  · rw [AlgHom.map_det]
    convert he using 2
    ext i j
    show _ = (if τ (e i) then _ else _)
    simp [hτ i, Alg.jac, AlgHom.mapMatrix_apply]

end LabCfg

/-- **Finiteness of normalized rigid configurations** (Lemma 2.2, step 4).  For each `k`, only
finitely many normalized tuples arise from rigid labelled configurations with `k + 4` points. -/
theorem finite_normalized (k : ℕ) :
    {N : Lab k → V3 | ∃ c : LabCfg k, Rigid c.img ∧ c.N = N}.Finite := by
  classical
  have hfin : (⋃ (p : (Fin k → Fin 3) × (Var k → Trip k)), (VR p.1) '' solSet p.1 p.2).Finite :=
    Set.finite_iUnion fun p => (solSet_finite p.1 p.2).image _
  refine hfin.subset ?_
  rintro N ⟨c, hrig, rfl⟩
  obtain ⟨e, he⟩ := c.exists_solSet hrig
  exact Set.mem_iUnion.2 ⟨(c.ch, e), c.y, he, c.VR_eq_N⟩

end BLBC
