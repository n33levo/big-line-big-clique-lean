import BLBC.Section7.Sequence

/-! §8.1. Quantile normalization for every permitted real fraction. -/
namespace BLBC.Sweep.Manuscript
open Finset Classical
noncomputable section
def orderStat (n : ℕ) (η : ℝ) : ℕ := ⌈(1-η)*n⌉₊
variable {B L Δ t n : ℕ} {P : Finset Pt} {D : SimpleGraph Pt} {w : Pt → Pt} {η : ℝ}

lemma allowed (hb : 0 < B) (L : ℕ) :
    1/(divisor B L : ℝ) < 1/(100*(B:ℝ)*(L+1)) := by
  unfold divisor
  push_cast
  exact one_div_lt_one_div_of_lt (by positivity)
    (by nlinarith [show (0:ℝ) < B * ((L:ℝ)+1) by positivity])

lemma index_le (hη : 0 < η) (n : ℕ) : orderStat n η ≤ n := by
  apply Nat.ceil_le.mpr
  nlinarith [show (0:ℝ) ≤ n by positivity]

lemma few_removed (hη : 0 < η) (n : ℕ) : ((n - orderStat n η : ℕ) : ℝ) ≤ η*n := by
  rw [Nat.cast_sub (index_le hη n)]
  unfold orderStat
  linarith [Nat.le_ceil ((1-η)*n)]

lemma arithmetic (hb : 0 < B) (hη : 0 < η) (he : η < 1/(100*(B:ℝ)*(L+1))) (n : ℕ) :
    100*(B*((L+1)*(n - orderStat n η))) ≤ n := by
  have h := (lt_div_iff₀ (by positivity : (0:ℝ) < 100*B*(L+1:ℝ))).mp he
  have h' := mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α := ℝ) n)
  have h'' := mul_le_mul_of_nonneg_left (few_removed hη n)
    (show 0 ≤ 100*(B:ℝ)*(L+1:ℝ) by positivity)
  suffices (100:ℝ)*(B*((L+1:ℝ)*((n-orderStat n η:ℕ):ℝ))) ≤ n by exact_mod_cast this
  linarith

lemma index_big (hb : 0 < B) (hη : 0 < η) (he : η < 1/(100*(B:ℝ)*(L+1)))
    (hn : 4*B*(L+2*Δ+3) ≤ n) :
    B * ((L+1)*(n - orderStat n η) + L + 2*Δ + 2) ≤ n - 1 := by
  have h := arithmetic hb hη he n
  simp only [mul_add,mul_assoc] at hn h ⊢
  omega

theorem lemma_8_1 (hB : ThmBound L t Δ B) (hb : 0 < B)
    (hη : 0 < η) (he : η < 1/(100*(B:ℝ)*(L+1))) (ha : Admissible L t Δ P D)
    (hw : IsMotion P w ∧ ¬ IsProjectiveOn P w) (hn : 4*B*(L+2*Δ+3) ≤ P.card) :
    ∃ v, IsMotion P v ∧ Quantile P v (orderStat P.card η) :=
  normalize_quantile hB hb ha hw (index_le hη _) (index_big hb hη he hn)

lemma index_eq (hb : 0 < B) (L n : ℕ) :
    orderStat n (1/(divisor B L:ℝ)) = cutoff B L n := by
  have hd := divisor_pos hb L
  have hd' : 0 < (divisor B L:ℝ) := by positivity
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    unfold cutoff
    rw [Nat.cast_sub (Nat.div_le_self _ _)]
    have h : ((n/divisor B L : ℕ):ℝ) ≤ (n:ℝ)/divisor B L := by
      apply (le_div_iff₀ hd').mpr
      exact_mod_cast Nat.div_mul_le_self n (divisor B L)
    rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
    linarith
  · by_contra! h
    have h₂ := (Nat.div_lt_iff_lt_mul hd).mp
      (show n/divisor B L < n-orderStat n (1/(divisor B L:ℝ)) by unfold cutoff at h; omega)
    have h₃ : (n:ℝ) < ((n:ℝ)-orderStat n (1/(divisor B L:ℝ)))*(divisor B L:ℝ) := by
      rw [← Nat.cast_sub (index_le (one_div_pos.mpr hd') n)]
      exact_mod_cast h₂
    have := (div_lt_iff₀ hd').mpr h₃
    have h₄ := few_removed (one_div_pos.mpr hd') n
    rw [Nat.cast_sub (index_le (one_div_pos.mpr hd') _), div_mul_eq_mul_div, one_mul] at h₄
    linarith

theorem chosen_quantile (hB : ThmBound L t Δ B) (hb : 0 < B)
    (ha : Admissible L t Δ P D) (hw : IsMotion P w ∧ ¬ IsProjectiveOn P w)
    (hn : 4*B*(L+2*Δ+3) ≤ P.card) :
    ∃ v, IsMotion P v ∧ Quantile P v (cutoff B L P.card) := by
  rw [← index_eq hb L]
  exact lemma_8_1 hB hb (one_div_pos.mpr (by exact_mod_cast divisor_pos hb L))
    (allowed hb L) ha hw hn

end
end BLBC.Sweep.Manuscript
