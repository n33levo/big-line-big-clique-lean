import BLBC.Lemma22.Windows

/-!
# Coordinates and incidence labels for the sweep

A single generic shear gives distinct abscissas without changing any label
or needing to transport the visibility graph. Ranks are one-based here.
-/
namespace BLBC.Sweep
noncomputable section
open Classical Finset

variable {P : Finset Pt} {i j k : Pt}

/-- Keep the original coordinates when the abscissas are already distinct.
This lets both sweeps use the same event order and block lemmas. -/
def axis (P : Finset Pt) : ℝ :=
  if Set.InjOn Prod.fst (P : Set Pt) then 0 else (events P).exists_notMem.choose
def X (P : Finset Pt) (i : Pt) : ℝ := (sh (axis P) i).1
def R (P : Finset Pt) (i : Pt) : ℝ := ((rank P (axis P) i : ℝ) + 1) / P.card

lemma axis_zero (h : Set.InjOn Prod.fst (P : Set Pt)) : axis P = 0 := ite_eq_left h

lemma X_true (h : Set.InjOn Prod.fst (P : Set Pt)) (i : Pt) : X P i = i.1 := by
  change i.1 + axis P * i.2 = _
  rw [axis_zero h,zero_mul,add_zero]

lemma X_inj (hi : i ∈ P) (hj : j ∈ P) (h : X P i = X P j) : i = j := by
  by_cases hjx : Set.InjOn Prod.fst (P : Set Pt)
  · rw [X_true hjx,X_true hjx] at h
    exact hjx hi hj h
  change i.1 + axis P * i.2 = j.1 + axis P * j.2 at h
  by_cases e : i.2 = j.2
  · rw [e] at h
    exact Prod.ext (by linarith) e
  · have he : ev i j = axis P := by
      rw [ev, div_eq_iff (sub_ne_zero.mpr (Ne.symm e))]
      linarith
    have hm : axis P ∈ events P := he ▸ ev_mem_events hi hj e
    rw [axis,ite_eq_right hjx] at hm
    exact False.elim ((events P).exists_notMem.choose_spec hm)

lemma X_mix (P : Finset Pt) (a b : ℝ) (i j : Pt) :
    X P (a • i + b • j) = a * X P i + b * X P j := by
  simp [X, sh_comb]

lemma R_pos (hi : i ∈ P) : 0 < R P i := by
  have hn := card_pos.mpr ⟨i, hi⟩
  unfold R
  positivity

lemma R_le (hi : i ∈ P) : R P i ≤ 1 := by
  have hn := card_pos.mpr ⟨i, hi⟩
  rw [R, div_le_iff₀ (by positivity : (0:ℝ) < P.card), one_mul]
  exact_mod_cast (rank_lt_card (s := axis P) hi : rank P (axis P) i + 1 ≤ P.card)

lemma R_strict (hi : i ∈ P) (h : X P i < X P j) : R P i < R P j := by
  have hn := card_pos.mpr ⟨i, hi⟩
  have hlt := rank_lt_of_lt (s := axis P) (q := j) hi
    (Prod.Lex.toLex_lt_toLex.mpr (.inl h))
  apply div_lt_div_of_pos_right _ (by positivity : (0:ℝ) < P.card)
  exact add_lt_add_left (Nat.cast_lt.mpr hlt) _

lemma R_strict_iff (hi : i ∈ P) (hj : j ∈ P) :
    R P i < R P j ↔ X P i < X P j := by
  refine ⟨fun h => ?_, R_strict hi⟩
  rcases lt_trichotomy (X P i) (X P j) with e|e|e
  · exact e
  · exact (h.ne (congrArg (R P) (X_inj hi hj e))).elim
  · exact absurd (R_strict hj e) (not_lt_of_ge h.le)

def pairs (P : Finset Pt) : Finset (Pt × Pt) :=
  (P ×ˢ P).filter fun p => X P p.1 < X P p.2

@[simp] lemma mem_pairs : (i,j) ∈ pairs P ↔ i ∈ P ∧ j ∈ P ∧ X P i < X P j := by
  simp [pairs, and_assoc]

def slope (P : Finset Pt) (i j : Pt) : ℝ := (j.2 - i.2) / (X P j - X P i)
def intercept (P : Finset Pt) (a : ℝ) (i : Pt) := i.2 - a * X P i
def below (P : Finset Pt) (i j : Pt) :=
  P.filter fun k => intercept P (slope P i j) k < intercept P (slope P i j) i
def block (P : Finset Pt) (i j : Pt) :=
  P.filter fun k => intercept P (slope P i j) k = intercept P (slope P i j) i

def massPoint (P : Finset Pt) (c : Pt → ℝ) : Pt :=
  ((∑ i ∈ P, c i) / P.card, (∑ i ∈ P, c i * R P i) / P.card)

def base (P : Finset Pt) (i j : Pt) : Pt :=
  massPoint P (fun k => if k ∈ below P i j then 1 else 0)

lemma intercept_eq_iff {a : ℝ} (h : X P i < X P j) :
    intercept P a j = intercept P a i ↔ slope P i j = a := by
  rw [slope, div_eq_iff (sub_ne_zero.mpr h.ne')]
  unfold intercept
  constructor <;> intro e <;> linarith

lemma intercept_mix (P : Finset Pt) (a u v : ℝ) (i j : Pt) :
    intercept P a (u • i + v • j) = u * intercept P a i + v * intercept P a j := by
  simp [intercept, X_mix]
  ring

lemma blocker (h : X P i < X P j) (hk : k ∈ openSegment ℝ i j) :
    X P i < X P k ∧ X P k < X P j ∧
    intercept P (slope P i j) k = intercept P (slope P i j) i := by
  obtain ⟨t, ht, ht', rfl⟩ := mem_openSegment_iff'.mp hk
  rw [X_mix, intercept_mix, (intercept_eq_iff h).mpr rfl]
  refine ⟨?_, ?_, by ring⟩
  · nlinarith [mul_pos ht (sub_pos.mpr h)]
  · nlinarith [mul_pos (sub_pos.mpr ht') (sub_pos.mpr h)]

lemma blocker_base (h : X P i < X P j) (hk : k ∈ openSegment ℝ i j) :
    base P i k = base P i j ∧ base P k j = base P i j := by
  obtain ⟨hik, hkj, he⟩ := blocker h hk
  have h₁ := (intercept_eq_iff hik).mp he
  have h₂ := (intercept_eq_iff hkj).mp (((intercept_eq_iff h).mpr rfl).trans he.symm)
  unfold base below
  rw [h₁, h₂, he]
  exact ⟨rfl, rfl⟩

lemma card_fiber {L : ℕ} (hL : LineBound P L) (a : ℝ) (i : Pt) :
    (P.filter fun k => intercept P a k = intercept P a i).card ≤ L := by
  have hu : ((1 - a * axis P, a) : Pt) ≠ 0 := by
    intro e
    have h : a = 0 := congrArg Prod.snd e
    simp [h] at e
  refine le_trans (card_le_card ?_) (card_on_line_le hL (Subset.refl P) (a := i) hu)
  intro k hk
  obtain ⟨hk, he⟩ := mem_filter.mp hk
  refine mem_filter.mpr ⟨hk, ?_⟩
  simp only [det2, Prod.fst_sub, Prod.snd_sub, intercept, X, sh] at he ⊢
  linarith

lemma card_block {L : ℕ} (hL : LineBound P L) (i j : Pt) : (block P i j).card ≤ L :=
  card_fiber hL _ _

end
end BLBC.Sweep
