import BLBC.Lemma22.Normalize
import BLBC.Lemma22.Windows
import BLBC.Lemma22.FiniteField
import BLBC.Counterexamples
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Lemma 2.2: arbitrarily large nonrigid admissible configurations

Assembly of the finite-field argument:

1. every window (a convex restriction of `m = k + 4` points) receives a labelling with a frame;
2. by `finite_normalized` only finitely many normalized tuples occur; their entries, the entries
   of the transitions between them, and the needed inverses generate a finitely generated ring
   `R = ℤ[T] ⊆ ℝ`, which maps to a finite field `F` (`Alg.exists_hom_finiteField`);
3. the change of normalization between overlapping windows is a scalar times a matrix of
   `GL₃(R)` (`transition_unique`); by connectivity of the windows (`all_windows`) every window's
   normalization is related to a fixed one by such a matrix;
4. reducing modulo `F` gives a well-defined injective map `P → ℙ²(F)`.

Hence the size of a configuration all of whose `m`-windows are rigid is bounded independently of
the configuration (`bounded_of_rigid_windows`), and Lemma 2.2 follows (`lemma_2_2`).
-/

namespace BLBC

open Matrix Classical

noncomputable section

lemma IsFrame.injective {v : Fin 4 → V3} (hv : IsFrame v) : Function.Injective v := by
  obtain ⟨h0, h1, h2, h3⟩ := hv
  have h01 : v 0 ≠ v 1 := fun h => h0 (by rw [h]; simp only [det3]; ring)
  have h02 : v 0 ≠ v 2 := fun h => h0 (by rw [h]; simp only [det3]; ring)
  have h03 : v 0 ≠ v 3 := fun h => h1 (by rw [h]; simp only [det3]; ring)
  have h12 : v 1 ≠ v 2 := fun h => h0 (by rw [h]; simp only [det3]; ring)
  have h13 : v 1 ≠ v 3 := fun h => h1 (by rw [h]; simp only [det3]; ring)
  have h23 : v 2 ≠ v 3 := fun h => h2 (by rw [h]; simp only [det3]; ring)
  intro i j hij
  fin_cases i <;> fin_cases j <;>
  first
    | rfl
    | exact absurd hij h01 | exact absurd hij.symm h01
    | exact absurd hij h02 | exact absurd hij.symm h02
    | exact absurd hij h03 | exact absurd hij.symm h03
    | exact absurd hij h12 | exact absurd hij.symm h12
    | exact absurd hij h13 | exact absurd hij.symm h13
    | exact absurd hij h23 | exact absurd hij.symm h23

variable {k : ℕ}

/-- **Every window has a labelling.** -/
theorem exists_labCfg {P W : Finset Pt} {L : ℕ} (hL : LineBound P L) (hW : W ⊆ P)
    (hcard : W.card = k + 4) (h3 : 3 * L < k + 4) : ∃ c : LabCfg k, c.img = W := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hfr⟩ := exists_frame hL hW (by omega)
  set f : Fin 4 → Pt := ![a, b, c, d]
  have hfr' : IsFrame fun q => hom (f q) := by
    convert hfr using 1; funext q; fin_cases q <;> rfl
  have hfinj : Function.Injective f := fun i j h => hfr'.injective (by simp only [h])
  have hfW : ∀ q, f q ∈ W := by intro q; fin_cases q <;> assumption
  set Rest := W \ Finset.univ.image f
  have hRest : Rest.card = k := by
    rw [Finset.card_sdiff_of_subset (by
      intro x hx; obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx; exact hfW q),
      Finset.card_image_of_injective _ hfinj, hcard]
    simp
  let e : Rest ≃ Fin k := Finset.equivFinOfCardEq hRest
  let pt : Lab k → Pt := Sum.elim f fun j => (e.symm j : Pt)
  have hinj : Function.Injective pt := by
    rintro (q | j) (q' | j') h
    · exact congrArg _ (hfinj h)
    · exfalso
      have := (e.symm j').2
      simp only [pt, Sum.elim_inl, Sum.elim_inr] at h
      rw [← h] at this
      exact (Finset.mem_sdiff.1 this).2 (Finset.mem_image_of_mem _ (Finset.mem_univ q))
    · exfalso
      have := (e.symm j).2
      simp only [pt, Sum.elim_inl, Sum.elim_inr] at h
      rw [h] at this
      exact (Finset.mem_sdiff.1 this).2 (Finset.mem_image_of_mem _ (Finset.mem_univ q'))
    · simp only [pt, Sum.elim_inr] at h
      exact congrArg _ (e.symm.injective (Subtype.ext h))
  refine ⟨⟨pt, hinj, hfr'⟩, ?_⟩
  ext x
  simp only [LabCfg.img, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q | j, rfl⟩
    · exact hfW q
    · exact (Finset.mem_sdiff.1 (e.symm j).2).1
  · intro hx
    by_cases hxf : x ∈ Finset.univ.image f
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hxf
      exact ⟨Sum.inl q, rfl⟩
    · have hxR : x ∈ Rest := Finset.mem_sdiff.2 ⟨hx, hxf⟩
      refine ⟨Sum.inr (e ⟨x, hxR⟩), ?_⟩
      simp [pt]

/-! ### The finitely generated ring of all normalized data -/

variable (k)

/-- Normalized tuples of rigid labelled configurations (a finite set). -/
def Nset : Set (Lab k → V3) := {N | ∃ c : LabCfg k, Rigid c.img ∧ c.N = N}

/-- A `2 × 2` minor of two vectors. -/
def minor (u v : V3) (i j : Fin 3) : ℝ := u i * v j - u j * v i

/-- The canonical transition between two frames. -/
@[irreducible] def trans (a b : Fin 4 → V3) : Matrix (Fin 3) (Fin 3) ℝ := (frameMat a)⁻¹ * frameMat b

/-- Generators: entries of normalized tuples, inverses of their minors, entries of transitions
between them, and inverses of the determinants of these transitions. -/
def Gens : Set ℝ :=
  {x | ∃ N ∈ Nset k, ∃ l i, x = N l i} ∪
  {x | ∃ N ∈ Nset k, ∃ l l' i j, x = (minor (N l) (N l') i j)⁻¹} ∪
  {x | ∃ N ∈ Nset k, ∃ N' ∈ Nset k, ∃ g g' : Fin 4 → Lab k, ∃ i j,
    x = trans (N ∘ g) (N' ∘ g') i j} ∪
  {x | ∃ N ∈ Nset k, ∃ N' ∈ Nset k, ∃ g g' : Fin 4 → Lab k,
    x = (trans (N ∘ g) (N' ∘ g')).det⁻¹}


/-- The ring `ℤ[T] ⊆ ℝ`. -/
abbrev RR : Subalgebra ℤ ℝ := Algebra.adjoin ℤ (Gens k)

/-- The inclusion `ℤ[T] → ℝ`. -/
def ιR : RR k →+* ℝ := (RR k).val.toRingHom

lemma ιR_injective : Function.Injective (ιR k) := Subtype.val_injective


variable {k}

lemma mem_RR_entry {N : Lab k → V3} (hN : N ∈ Nset k) (l : Lab k) (i : Fin 3) : N l i ∈ RR k :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨N, hN, l, i, rfl⟩)))

lemma mem_RR_minor {N : Lab k → V3} (hN : N ∈ Nset k) (l l' : Lab k) (i j : Fin 3) :
    (minor (N l) (N l') i j)⁻¹ ∈ RR k :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨N, hN, l, l', i, j, rfl⟩)))

lemma mem_RR_trans {N N' : Lab k → V3} (hN : N ∈ Nset k) (hN' : N' ∈ Nset k)
    (g g' : Fin 4 → Lab k) (i j : Fin 3) : trans (N ∘ g) (N' ∘ g') i j ∈ RR k :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨N, hN, N', hN', g, g', i, j, rfl⟩))

lemma mem_RR_transdet {N N' : Lab k → V3} (hN : N ∈ Nset k) (hN' : N' ∈ Nset k)
    (g g' : Fin 4 → Lab k) : (trans (N ∘ g) (N' ∘ g')).det⁻¹ ∈ RR k :=
  Algebra.subset_adjoin (Or.inr ⟨N, hN, N', hN', g, g', rfl⟩)

/-- A normalized vector as a vector over `ℤ[T]`. -/
def vR (c : LabCfg k) (hc : Rigid c.img) (l : Lab k) : Fin 3 → RR k :=
  fun i => ⟨c.N l i, mem_RR_entry ⟨c, hc, rfl⟩ l i⟩

/-- Real image of an `ℤ[T]`-vector. -/
def ιv (v : Fin 3 → RR k) : V3 := fun i => ιR k (v i)

lemma ιv_vR (c : LabCfg k) (hc : Rigid c.img) (l : Lab k) : ιv (vR c hc l) = c.N l := rfl

lemma ιv_mulVec (A : Matrix (Fin 3) (Fin 3) (RR k)) (v : Fin 3 → RR k) :
    ιv (A *ᵥ v) = A.map (ιR k) *ᵥ ιv v := by
  funext i
  exact RingHom.map_mulVec (ιR k) A v i

lemma ιv_smul (a : RR k) (v : Fin 3 → RR k) : ιv (a • v) = ιR k a • ιv v := by
  funext i; simp [ιv]

/-- Normalizations related to a fixed one by a scalar times a matrix of `GL₃(ℤ[T])`. -/
def GoodL (c₀ c : LabCfg k) : Prop :=
  ∃ A : Matrix (Fin 3) (Fin 3) (RR k), IsUnit A.det ∧
    ∃ lam : ℝ, lam ≠ 0 ∧ c₀.M * c.M⁻¹ = lam • A.map (ιR k)

lemma goodL_self (c₀ : LabCfg k) : GoodL c₀ c₀ :=
  ⟨1, by simp, 1, one_ne_zero, by
    rw [Matrix.mul_nonsing_inv _ c₀.isUnit_M, one_smul]; ext i j; simp [Matrix.one_apply]⟩

lemma isUnit_inv_det (c : LabCfg k) : IsUnit (c.M⁻¹).det := isUnit_nonsing_inv_det _ c.isUnit_M

/-- **Transitions across an overlap containing a frame.** -/
theorem goodL_trans {P : Finset Pt} {L : ℕ} (hL : LineBound P L) {c₀ c c' : LabCfg k}
    (hc : Rigid c.img) (hc' : Rigid c'.img) (hsub : c.img ⊆ P)
    (h3 : 3 * L < (c.img ∩ c'.img).card) (hg : GoodL c₀ c) : GoodL c₀ c' := by
  obtain ⟨A, hA, lam, hlam, hAeq⟩ := hg
  obtain ⟨a, ha, b, hb, c1, hc1, d, hd, hfr⟩ :=
    exists_frame hL (Finset.inter_subset_left.trans hsub) h3
  set f : Fin 4 → Pt := ![a, b, c1, d]
  have hfr' : IsFrame fun q => hom (f q) := by
    convert hfr using 1; funext q; fin_cases q <;> rfl
  have hfS : ∀ q, f q ∈ c.img ∩ c'.img := by intro q; fin_cases q <;> assumption
  have hg1 : ∀ q, ∃ l, c.pt l = f q := fun q => by
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 (Finset.mem_inter.1 (hfS q)).1; exact ⟨l, hl⟩
  have hg2 : ∀ q, ∃ l, c'.pt l = f q := fun q => by
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 (Finset.mem_inter.1 (hfS q)).2; exact ⟨l, hl⟩
  choose g hg using hg1
  choose g' hg' using hg2
  choose r hr0 hr using c.N_eq_smul
  choose r' hr0' hr' using c'.N_eq_smul
  have hav : IsFrame (c.N ∘ g) := by
    have := isFrame_of_mulVec hfr' (isUnit_iff_ne_zero.1 c.isUnit_M) (r := fun q => r (g q))
      (fun q => hr0 _)
    convert this using 1; funext q; simp only [Function.comp, hr, hg]
  have hbv : IsFrame (c'.N ∘ g') := by
    have := isFrame_of_mulVec hfr' (isUnit_iff_ne_zero.1 c'.isUnit_M) (r := fun q => r' (g' q))
      (fun q => hr0' _)
    convert this using 1; funext q; simp only [Function.comp, hr', hg']
  have hMc'' : c'.M⁻¹ * c'.M = 1 := Matrix.nonsing_inv_mul _ c'.isUnit_M
  have hMc : c.M⁻¹ * c.M = 1 := Matrix.nonsing_inv_mul _ c.isUnit_M
  set X := c.M * c'.M⁻¹ with hXdef
  have hX : ∀ q, ∃ t : ℝ, X *ᵥ (c'.N ∘ g') q = t • (c.N ∘ g) q := by
    intro q
    refine ⟨r' (g' q) * (r (g q))⁻¹, ?_⟩
    simp only [Function.comp, hr', hr, hg, hg', X, mulVec_smul, mulVec_mulVec, Matrix.mul_assoc,
      hMc'', Matrix.mul_one, smul_smul]
    rw [mul_assoc, inv_mul_cancel₀ (hr0 _), mul_one]
  obtain ⟨κ, hκ⟩ := transition_unique hav hbv X hX
  have hXdet : X.det ≠ 0 := by
    rw [hXdef, det_mul]
    exact (c.isUnit_M.mul (isUnit_inv_det c')).ne_zero
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hκ
    rw [hκ, det_zero] at hXdet
    exact hXdet rfl
  have hNc : c.N ∈ Nset k := ⟨c, hc, rfl⟩
  have hNc' : c'.N ∈ Nset k := ⟨c', hc', rfl⟩
  let TR : Matrix (Fin 3) (Fin 3) (RR k) := fun i j => ⟨_, mem_RR_trans hNc hNc' g g' i j⟩
  have hTR : TR.map (ιR k) = trans (c.N ∘ g) (c'.N ∘ g') := by
    ext i j; rfl
  have htdet : (trans (c.N ∘ g) (c'.N ∘ g')).det ≠ 0 := by
    rw [trans, det_mul]
    exact ((isUnit_nonsing_inv_det _ (isUnit_frameMat_det hav)).mul
      (isUnit_frameMat_det hbv)).ne_zero
  have hTRdet : ιR k TR.det = (trans (c.N ∘ g) (c'.N ∘ g')).det := by
    rw [RingHom.map_det]; exact congrArg Matrix.det hTR
  have hTRu : IsUnit TR.det := by
    refine IsUnit.of_mul_eq_one (⟨_, mem_RR_transdet hNc hNc' g g'⟩ : RR k) ?_
    apply ιR_injective k
    rw [map_mul, map_one, hTRdet]
    exact mul_inv_cancel₀ htdet
  refine ⟨A * TR, by rw [det_mul]; exact hA.mul hTRu, lam * κ, mul_ne_zero hlam hκ0, ?_⟩
  calc c₀.M * c'.M⁻¹ = (c₀.M * c.M⁻¹) * X := by
        rw [hXdef, Matrix.mul_assoc, ← Matrix.mul_assoc c.M⁻¹, hMc, Matrix.one_mul]
    _ = (lam • A.map (ιR k)) * (κ • TR.map (ιR k)) := by rw [hAeq, hκ, hTR, trans]
    _ = (lam * κ) • (A * TR).map (ιR k) := by
        rw [Matrix.map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-! ### Path independence and distinctness -/

lemma ιv_injective {u v : Fin 3 → RR k} (h : ιv u = ιv v) : u = v :=
  funext fun i => ιR_injective k (congrFun h i)

/-- The real image of a transported representative. -/
lemma ιv_transported {c₀ c : LabCfg k} (hc : Rigid c.img) (l : Lab k)
    {A : Matrix (Fin 3) (Fin 3) (RR k)} {lam : ℝ} (hlam : lam ≠ 0)
    (e : c₀.M * c.M⁻¹ = lam • A.map (ιR k)) {r : ℝ}
    (hr : c.N l = r • (c.M *ᵥ hom (c.pt l))) :
    ιv (A *ᵥ vR c hc l) = (lam⁻¹ * r) • (c₀.M *ᵥ hom (c.pt l)) := by
  have hA : A.map (ιR k) = lam⁻¹ • (c₀.M * c.M⁻¹) := by
    rw [e, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  rw [ιv_mulVec, ιv_vR, hr, hA, Matrix.smul_mulVec, mulVec_smul, mulVec_mulVec,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ c.isUnit_M, Matrix.mul_one, smul_smul]

/-- **Path independence.**  Two transported representatives of the same point differ by a
scalar of `ℤ[T]`. -/
theorem rep_eq {c₀ c₁ c₂ : LabCfg k} (h₁ : Rigid c₁.img) (h₂ : Rigid c₂.img) {l₁ l₂ : Lab k}
    (hp : c₁.pt l₁ = c₂.pt l₂) {A₁ A₂ : Matrix (Fin 3) (Fin 3) (RR k)} (hA₁ : IsUnit A₁.det)
    {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0)
    (e₁ : c₀.M * c₁.M⁻¹ = lam₁ • A₁.map (ιR k)) (e₂ : c₀.M * c₂.M⁻¹ = lam₂ • A₂.map (ιR k)) :
    ∃ ν : RR k, A₂ *ᵥ vR c₂ h₂ l₂ = ν • (A₁ *ᵥ vR c₁ h₁ l₁) := by
  obtain ⟨r₁, hr₁0, hr₁⟩ := c₁.N_eq_smul l₁
  obtain ⟨r₂, hr₂0, hr₂⟩ := c₂.N_eq_smul l₂
  have k1 := ιv_transported h₁ l₁ hlam₁ e₁ hr₁
  have k2 := ιv_transported h₂ l₂ hlam₂ e₂ hr₂
  rw [← hp] at k2
  have hα₁ : lam₁⁻¹ * r₁ ≠ 0 := mul_ne_zero (inv_ne_zero hlam₁) hr₁0
  set j₁ := chartIdx (c₁.M *ᵥ hom (c₁.pt l₁))
  have hj₁ : c₁.N l₁ j₁ = 1 := cn_chartIdx (c₁.M_mulVec_ne_zero _)
  set B := A₁⁻¹
  have hBA : B * A₁ = 1 := Matrix.nonsing_inv_mul _ hA₁
  have hB1 : ιv (B *ᵥ (A₁ *ᵥ vR c₁ h₁ l₁)) = c₁.N l₁ := by
    rw [mulVec_mulVec, hBA, one_mulVec]; rfl
  have hBw : B.map (ιR k) *ᵥ (c₀.M *ᵥ hom (c₁.pt l₁)) = (lam₁⁻¹ * r₁)⁻¹ • c₁.N l₁ := by
    rw [← hB1, ιv_mulVec, k1, mulVec_smul, smul_smul, inv_mul_cancel₀ hα₁, one_smul]
  have hB2 : ιv (B *ᵥ (A₂ *ᵥ vR c₂ h₂ l₂)) = ((lam₂⁻¹ * r₂) * (lam₁⁻¹ * r₁)⁻¹) • c₁.N l₁ := by
    rw [ιv_mulVec, k2, mulVec_smul, hBw, smul_smul]
  have hν : ιR k ((B *ᵥ (A₂ *ᵥ vR c₂ h₂ l₂)) j₁) = (lam₂⁻¹ * r₂) * (lam₁⁻¹ * r₁)⁻¹ := by
    have := congrFun hB2 j₁
    simp only [Pi.smul_apply, smul_eq_mul, hj₁, mul_one] at this
    exact this
  refine ⟨(B *ᵥ (A₂ *ᵥ vR c₂ h₂ l₂)) j₁, ιv_injective ?_⟩
  rw [ιv_smul, hν, k1, k2, smul_smul, mul_assoc, inv_mul_cancel₀ hα₁, mul_one]

lemma det3_eq_minors (u v w : V3) :
    det3 u v w = w 0 * minor u v 1 2 - w 1 * minor u v 0 2 + w 2 * minor u v 0 1 := by
  simp only [det3, minor]; ring

/-- Normalized vectors of distinct labels are not proportional. -/
lemma exists_minor_ne (c : LabCfg k) {l l' : Lab k} (h : l ≠ l') :
    ∃ i j, minor (c.N l) (c.N l') i j ≠ 0 := by
  by_contra hall
  push Not at hall
  have hpq : c.pt l' - c.pt l ≠ 0 := sub_ne_zero.2 fun h' => h (c.inj h'.symm)
  set d := c.pt l' - c.pt l
  set z := c.pt l + (-d.2, d.1)
  obtain ⟨r, hr0, hr⟩ := c.N_eq_smul l
  obtain ⟨r', hr0', hr'⟩ := c.N_eq_smul l'
  have h1 : det3 (c.N l) (c.N l') ((1 : ℝ) • (c.M *ᵥ hom z)) = 0 := by
    rw [det3_eq_minors, hall, hall, hall]; ring
  rw [hr, hr', det3_smul, det3_mulVec, det3_hom] at h1
  have hd : det2 d (z - c.pt l) = d.1 ^ 2 + d.2 ^ 2 := by
    simp only [z, add_sub_cancel_left, det2]; ring
  have hpos : 0 < d.1 ^ 2 + d.2 ^ 2 := by
    rcases (show d.1 ≠ 0 ∨ d.2 ≠ 0 by
      by_contra h'; push Not at h'; exact hpq (Prod.ext h'.1 h'.2)) with h' | h'
    · have := pow_pos (abs_pos.2 h') 2; rw [sq_abs] at this; nlinarith [sq_nonneg d.2]
    · have := pow_pos (abs_pos.2 h') 2; rw [sq_abs] at this; nlinarith [sq_nonneg d.1]
  rw [hd] at h1
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hr0 hr0') one_ne_zero)
    (mul_ne_zero (isUnit_iff_ne_zero.1 c.isUnit_M) hpos.ne') h1

section Reduction

variable {F : Type} [Field F] (φ : RR k →+* F)

/-- The reduction of a transported representative. -/
def redv (c : LabCfg k) (hc : Rigid c.img) (l : Lab k) (A : Matrix (Fin 3) (Fin 3) (RR k)) :
    Fin 3 → F :=
  fun i => φ ((A *ᵥ vR c hc l) i)

lemma redv_eq (c : LabCfg k) (hc : Rigid c.img) (l : Lab k) (A : Matrix (Fin 3) (Fin 3) (RR k)) :
    redv φ c hc l A = A.map φ *ᵥ fun i => φ (vR c hc l i) :=
  funext fun i => RingHom.map_mulVec φ A _ i

lemma isUnit_map {A : Matrix (Fin 3) (Fin 3) (RR k)} (hA : IsUnit A.det) : IsUnit (A.map φ) := by
  rw [Matrix.isUnit_iff_isUnit_det, show A.map φ = φ.mapMatrix A from rfl, ← RingHom.map_det]
  exact hA.map φ

lemma redv_ne_zero (c : LabCfg k) (hc : Rigid c.img) (l : Lab k)
    {A : Matrix (Fin 3) (Fin 3) (RR k)} (hA : IsUnit A.det) : redv φ c hc l A ≠ 0 := by
  intro h
  rw [redv_eq, ← Matrix.mulVec_zero (A.map φ)] at h
  have h' := (Matrix.mulVec_injective_iff_isUnit.2 (isUnit_map φ hA)) h
  have hj := cn_chartIdx (c.M_mulVec_ne_zero (c.pt l))
  have hv1 : vR c hc l (chartIdx (c.M *ᵥ hom (c.pt l))) = 1 := Subtype.ext hj
  have := congrFun h' (chartIdx (c.M *ᵥ hom (c.pt l)))
  simp only [hv1, map_one, Pi.zero_apply] at this
  exact one_ne_zero this

/-- **Distinct labels of one window reduce to distinct points.** -/
theorem rep_ne {c : LabCfg k} (hc : Rigid c.img) {l l' : Lab k} (hll : l ≠ l')
    {A : Matrix (Fin 3) (Fin 3) (RR k)} (hA : IsUnit A.det) (a : F) :
    a • redv φ c hc l' A ≠ redv φ c hc l A := by
  intro h
  rw [redv_eq, redv_eq, ← mulVec_smul] at h
  have hv := (Matrix.mulVec_injective_iff_isUnit.2 (isUnit_map φ hA)) h
  obtain ⟨i, j, hij⟩ := exists_minor_ne c hll
  set mR : RR k := vR c hc l i * vR c hc l' j - vR c hc l j * vR c hc l' i
  have hmR : ιR k mR = minor (c.N l) (c.N l') i j := by
    simp only [mR, map_sub, map_mul]; rfl
  have hinv : mR * ⟨_, mem_RR_minor ⟨c, hc, rfl⟩ l l' i j⟩ = 1 := by
    apply ιR_injective k
    rw [map_mul, map_one, hmR]
    exact mul_inv_cancel₀ hij
  have h0 : φ mR = 0 := by
    have hi := congrFun hv i
    have hj := congrFun hv j
    simp only [Pi.smul_apply, smul_eq_mul] at hi hj
    simp only [mR, map_sub, map_mul, ← hi, ← hj]
    ring
  have := congrArg φ hinv
  rw [map_mul, h0, zero_mul, map_one] at this
  exact zero_ne_one this

end Reduction

/-! ### The bound -/


/-! ### Lemma 2.2 -/

lemma admissible_of_convexRestriction {L t Δ : ℕ} {P W : Finset Pt} {Del : SimpleGraph Pt}
    (h : Admissible L t Δ P Del) (hW : ConvexRestriction P W) : Admissible L t Δ W Del := by
  obtain ⟨hL, hD, hno⟩ := h
  refine ⟨hL.mono hW.1, hD.mono hW.1, fun ⟨K, hK, hKc⟩ => hno ⟨K, ?_, hKc⟩⟩
  exact hK.of_blockerClosed hW.blockerClosed


end

end BLBC
