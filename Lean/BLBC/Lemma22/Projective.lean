import BLBC.Geometry
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Projective frames and normalization (Lemma 2.2, steps 1–2)

Homogeneous coordinates `hom p = (p.1, p.2, 1)`, the `3 × 3` determinant `det3`, projective
frames (four vectors, no three linearly dependent), the canonical normalizing matrix `frameMat`
sending a frame to the standard frame `E` up to scalars, the uniqueness statement (a matrix
fixing the standard frame up to scalars is scalar), and chart normalization `cn`.
-/

namespace BLBC

open Matrix

abbrev V3 := Fin 3 → ℝ

/-- Homogeneous coordinates. -/
def hom (p : Pt) : V3 := ![p.1, p.2, 1]

/-- The `3 × 3` determinant of three column vectors, over any commutative ring. -/
def det3 {R : Type*} [CommRing R] (a b c : Fin 3 → R) : R :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

lemma det3_hom (p q r : Pt) : det3 (hom p) (hom q) (hom r) = det2 (q - p) (r - p) := by
  simp [det3, hom, det2]; ring

lemma det3_mulVec (M : Matrix (Fin 3) (Fin 3) ℝ) (a b c : V3) :
    det3 (M *ᵥ a) (M *ᵥ b) (M *ᵥ c) = M.det * det3 a b c := by
  simp [det3, mulVec, dotProduct, Fin.sum_univ_three, det_fin_three]; ring

lemma det3_smul (x y z : ℝ) (a b c : V3) :
    det3 (x • a) (y • b) (z • c) = x * y * z * det3 a b c := by
  simp [det3]; ring

lemma det3_add_left (a a' b c : V3) : det3 (a + a') b c = det3 a b c + det3 a' b c := by
  simp [det3]; ring

lemma det3_self_left (a c : V3) : det3 a a c = 0 := by simp [det3]; ring

lemma det3_swap12 (a b c : V3) : det3 b a c = - det3 a b c := by simp [det3]; ring

lemma det3_swap23 (a b c : V3) : det3 a c b = - det3 a b c := by simp [det3]; ring

lemma hom_ne_zero (p : Pt) : hom p ≠ 0 := fun h => by
  have := congrFun h 2; simp [hom] at this

/-- The standard projective frame. -/
def E : Fin 4 → V3 := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]]

/-- Four vectors, no three linearly dependent. -/
def IsFrame (v : Fin 4 → V3) : Prop :=
  det3 (v 0) (v 1) (v 2) ≠ 0 ∧ det3 (v 0) (v 1) (v 3) ≠ 0 ∧
    det3 (v 0) (v 2) (v 3) ≠ 0 ∧ det3 (v 1) (v 2) (v 3) ≠ 0

lemma isFrame_E : IsFrame E := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [det3, E]

/-! ### The normalizing matrix -/

/-- `v 3 = α v 0 + β v 1 + γ v 2` by Cramer's rule. -/
noncomputable def frameCoef (v : Fin 4 → V3) : Fin 3 → ℝ :=
  ![det3 (v 3) (v 1) (v 2) / det3 (v 0) (v 1) (v 2),
    det3 (v 0) (v 3) (v 2) / det3 (v 0) (v 1) (v 2),
    det3 (v 0) (v 1) (v 3) / det3 (v 0) (v 1) (v 2)]

/-- The matrix with columns `α v₀, β v₁, γ v₂`; it sends `E k ↦ v k` up to scalars. -/
noncomputable def frameCol (v : Fin 4 → V3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => frameCoef v j * v j.castSucc i

lemma frameCol_det (v : Fin 4 → V3) :
    (frameCol v).det = frameCoef v 0 * frameCoef v 1 * frameCoef v 2 * det3 (v 0) (v 1) (v 2) := by
  simp only [det_fin_three, frameCol, of_apply, det3,
    show (Fin.castSucc (0 : Fin 3) : Fin 4) = 0 from rfl,
    show (Fin.castSucc (1 : Fin 3) : Fin 4) = 1 from rfl,
    show (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 from rfl]
  ring

lemma frameCoef_ne_zero {v : Fin 4 → V3} (hv : IsFrame v) (k : Fin 3) : frameCoef v k ≠ 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := hv
  fin_cases k <;> simp only [frameCoef] <;> simp only [Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val] <;> refine div_ne_zero ?_ h0
  · rw [show det3 (v 3) (v 1) (v 2) = det3 (v 1) (v 2) (v 3) by simp [det3]; ring]; exact h3
  · rw [show det3 (v 0) (v 3) (v 2) = - det3 (v 0) (v 2) (v 3) by simp [det3]; ring]
    exact neg_ne_zero.mpr h2
  · exact h1

lemma isUnit_frameCol_det {v : Fin 4 → V3} (hv : IsFrame v) : IsUnit (frameCol v).det := by
  rw [frameCol_det, isUnit_iff_ne_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (frameCoef_ne_zero hv 0) (frameCoef_ne_zero hv 1))
    (frameCoef_ne_zero hv 2)) hv.1

lemma frameCol_mulVec_E (v : Fin 4 → V3) (hv : IsFrame v) :
    ∀ k : Fin 4, ∃ c : ℝ, c ≠ 0 ∧ frameCol v *ᵥ E k = c • v k := by
  have hD := hv.1
  intro k
  fin_cases k
  · exact ⟨frameCoef v 0, frameCoef_ne_zero hv 0, by
      ext i; fin_cases i <;> simp [frameCol, E, mulVec, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨frameCoef v 1, frameCoef_ne_zero hv 1, by
      ext i; fin_cases i <;> simp [frameCol, E, mulVec, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨frameCoef v 2, frameCoef_ne_zero hv 2, by
      ext i; fin_cases i <;> simp [frameCol, E, mulVec, dotProduct, Fin.sum_univ_three]⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    ext i
    fin_cases i <;>
    · simp [frameCol, E, mulVec, dotProduct, Fin.sum_univ_three, frameCoef]
      field_simp
      simp [det3]
      ring

/-- The canonical normalizing matrix of a frame: it sends `v k` to a nonzero multiple of `E k`. -/
noncomputable def frameMat (v : Fin 4 → V3) : Matrix (Fin 3) (Fin 3) ℝ := (frameCol v)⁻¹

lemma isUnit_frameMat_det {v : Fin 4 → V3} (hv : IsFrame v) : IsUnit (frameMat v).det := by
  exact isUnit_nonsing_inv_det _ (isUnit_frameCol_det hv)

lemma frameMat_mulVec {v : Fin 4 → V3} (hv : IsFrame v) (k : Fin 4) :
    ∃ c : ℝ, c ≠ 0 ∧ frameMat v *ᵥ v k = c • E k := by
  obtain ⟨c, hc, h⟩ := frameCol_mulVec_E v hv k
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  have : v k = c⁻¹ • (frameCol v *ᵥ E k) := by rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [this, mulVec_smul, frameMat, mulVec_mulVec, nonsing_inv_mul _ (isUnit_frameCol_det hv),
    one_mulVec]

/-! ### Uniqueness: the stabilizer of the standard frame consists of scalars -/

theorem eq_smul_one_of_fix_E (X : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 4 → ℝ)
    (h : ∀ k, X *ᵥ E k = c k • E k) : X = c 3 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [E, mulVec, dotProduct, Fin.sum_univ_three, funext_iff, Fin.forall_fin_succ,
    Fin.isValue] at h0 h1 h2 h3
  simp at h0 h1 h2 h3
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- **Transitions are unique up to scalars.**  A matrix sending the frame `b` to the frame `a`
(up to scalars) is a multiple of the canonical transition `(frameMat a)⁻¹ * frameMat b`. -/
theorem transition_unique {a b : Fin 4 → V3} (ha : IsFrame a) (hb : IsFrame b)
    (X : Matrix (Fin 3) (Fin 3) ℝ) (hX : ∀ q, ∃ t : ℝ, X *ᵥ b q = t • a q) :
    ∃ κ : ℝ, X = κ • ((frameMat a)⁻¹ * frameMat b) := by
  have hua := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_frameMat_det ha)
  have hub := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_frameMat_det hb)
  set Y := frameMat a * X * (frameMat b)⁻¹
  have hY : ∀ q, ∃ t : ℝ, Y *ᵥ E q = t • E q := by
    intro q
    obtain ⟨cb, hcb, hb'⟩ := frameMat_mulVec hb q
    obtain ⟨ca, -, ha'⟩ := frameMat_mulVec ha q
    obtain ⟨t, ht⟩ := hX q
    have hinv : (frameMat b)⁻¹ *ᵥ E q = cb⁻¹ • b q := by
      have : E q = cb⁻¹ • (frameMat b *ᵥ b q) := by
        rw [hb', smul_smul, inv_mul_cancel₀ hcb, one_smul]
      rw [this, mulVec_smul, mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hub), one_mulVec]
    refine ⟨cb⁻¹ * t * ca, ?_⟩
    simp only [Y, ← mulVec_mulVec, hinv, mulVec_smul, ht, ha', smul_smul]
    congr 1; ring
  choose t ht using hY
  have hYs := eq_smul_one_of_fix_E Y t ht
  refine ⟨t 3, ?_⟩
  have : X = (frameMat a)⁻¹ * Y * frameMat b := by
    simp only [Y, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hua), Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hub),
      Matrix.mul_one]
  rw [this, hYs, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- Frames are preserved by invertible matrices and nonzero rescaling. -/
lemma isFrame_of_mulVec {v : Fin 4 → V3} (hv : IsFrame v) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.det ≠ 0) {r : Fin 4 → ℝ} (hr : ∀ q, r q ≠ 0) :
    IsFrame fun q => r q • (M *ᵥ v q) := by
  obtain ⟨h0, h1, h2, h3⟩ := hv
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [det3_smul, det3_mulVec] <;>
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hr _) (hr _)) (hr _)) (mul_ne_zero hM ‹_›)

/-! ### Chart normalization -/

/-- Scale a vector so that its first nonzero entry equals `1`. -/
noncomputable def cn (v : V3) : V3 :=
  if v 0 ≠ 0 then (v 0)⁻¹ • v else if v 1 ≠ 0 then (v 1)⁻¹ • v else (v 2)⁻¹ • v

/-- The index of the first nonzero entry (the chart). -/
noncomputable def chartIdx (v : V3) : Fin 3 :=
  if v 0 ≠ 0 then 0 else if v 1 ≠ 0 then 1 else 2

lemma cn_eq_smul {v : V3} (hv : v ≠ 0) : ∃ c : ℝ, c ≠ 0 ∧ cn v = c • v := by
  unfold cn
  split_ifs with h0 h1
  · exact ⟨_, inv_ne_zero h0, rfl⟩
  · exact ⟨_, inv_ne_zero h1, rfl⟩
  · refine ⟨_, inv_ne_zero fun h2 => hv ?_, rfl⟩
    push Not at h0 h1
    ext i; fin_cases i <;> simp [h0, h1, h2]

lemma cn_chartIdx {v : V3} (hv : v ≠ 0) : cn v (chartIdx v) = 1 := by
  unfold cn chartIdx
  split_ifs with h0 h1
  · simp [h0]
  · simp [h1]
  · have h2 : v 2 ≠ 0 := fun h2 => hv (by
      push Not at h0 h1; ext i; fin_cases i <;> simp [h0, h1, h2])
    simp [h2]

lemma cn_smul {v : V3} {c : ℝ} (hc : c ≠ 0) : cn (c • v) = cn v := by
  unfold cn
  simp only [Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hc, false_or, smul_smul]
  split_ifs <;> congr 1 <;> field_simp

lemma cn_E (k : Fin 4) : cn (E k) = E k := by
  fin_cases k <;> simp [cn, E]

/-- Proportionality by a nonzero scalar. -/
def Prop' (u v : V3) : Prop := ∃ c : ℝ, c ≠ 0 ∧ u = c • v

/-! ### Existence of frames -/

/-- Points of `S` on the line through `a` with direction `u`. -/
lemma card_on_line_le {P S : Finset Pt} {L : ℕ} (hL : LineBound P L) (hS : S ⊆ P) {a u : Pt}
    (hu : u ≠ 0) :
    (S.filter fun x => det2 u (x - a) = 0).card ≤ L := by
  classical
  by_cases hne : (S.filter fun x => det2 u (x - a) = 0).Nonempty
  · obtain ⟨b, hb⟩ := hne
    refine hL _ ((Finset.filter_subset _ _).trans hS) ?_
    refine collinear_of_det2 (p := b) (v := u) (by exact_mod_cast hb) hu fun q hq => ?_
    have hq' := (Finset.mem_filter.1 (by exact_mod_cast hq)).2
    have hb' := (Finset.mem_filter.1 hb).2
    have : q - b = (q - a) - (b - a) := by abel
    rw [this, det2_sub_right, hq', hb', sub_zero]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

theorem exists_frame {P S : Finset Pt} {L : ℕ} (hL : LineBound P L) (hS : S ⊆ P)
    (hcard : 3 * L < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, IsFrame ![hom a, hom b, hom c, hom d] := by
  classical
  obtain ⟨a, ha⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have hL1 : 1 ≤ L := by
    have := hL {a} (Finset.singleton_subset_iff.2 (hS ha)) (by simp [collinear_singleton])
    simpa using this
  -- a second point
  obtain ⟨b, hb, hab⟩ : ∃ b ∈ S, b ≠ a := by
    by_contra h
    push Not at h
    have : S ⊆ {a} := fun x hx => Finset.mem_singleton.2 (h x hx)
    have := Finset.card_le_card this
    simp at this; omega
  have hu : b - a ≠ 0 := sub_ne_zero.2 hab
  -- a third point off the line `ab`
  obtain ⟨c, hc, hcab⟩ : ∃ c ∈ S, det2 (b - a) (c - a) ≠ 0 := by
    by_contra h
    push Not at h
    have : S.filter (fun x => det2 (b - a) (x - a) = 0) = S := Finset.filter_true_of_mem h
    have := card_on_line_le hL hS (a := a) hu
    rw [‹S.filter _ = S›] at this; omega
  have hv : c - a ≠ 0 := fun h => hcab (by rw [h]; simp [det2])
  have hw : c - b ≠ 0 := fun h => hcab (by
    rw [sub_eq_zero] at h; subst h; simp [det2]; ring)
  -- a fourth point off the three sides
  obtain ⟨d, hd, hd1, hd2, hd3⟩ : ∃ d ∈ S, det2 (b - a) (d - a) ≠ 0 ∧ det2 (c - a) (d - a) ≠ 0 ∧
      det2 (c - b) (d - b) ≠ 0 := by
    by_contra h
    push Not at h
    have hsub : S ⊆ S.filter (fun x => det2 (b - a) (x - a) = 0) ∪
        S.filter (fun x => det2 (c - a) (x - a) = 0) ∪
        S.filter (fun x => det2 (c - b) (x - b) = 0) := by
      intro x hx
      by_cases h1 : det2 (b - a) (x - a) = 0
      · simp [hx, h1]
      by_cases h2 : det2 (c - a) (x - a) = 0
      · simp [hx, h2]
      simp [hx, h x hx h1 h2]
    have c1 := Finset.card_le_card hsub
    have c2 := Finset.card_union_le (S.filter (fun x => det2 (b - a) (x - a) = 0) ∪
        S.filter (fun x => det2 (c - a) (x - a) = 0))
      (S.filter (fun x => det2 (c - b) (x - b) = 0))
    have c3 := Finset.card_union_le (S.filter (fun x => det2 (b - a) (x - a) = 0))
        (S.filter (fun x => det2 (c - a) (x - a) = 0))
    have h1 := card_on_line_le hL hS (a := a) hu
    have h2 := card_on_line_le hL hS (a := a) hv
    have h3 := card_on_line_le hL hS (a := b) hw
    omega
  refine ⟨a, ha, b, hb, c, hc, d, hd, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.cons_val, Fin.isValue] <;> rw [det3_hom]
  · exact hcab
  · exact hd1
  · exact hd2
  · exact hd3

end BLBC
