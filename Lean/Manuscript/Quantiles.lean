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


end
end BLBC.Sweep.Manuscript
