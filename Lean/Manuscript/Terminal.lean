import Manuscript.RankTests
import BLBC.Section8.Scores

/-! §11.2. Apply the weighted prefix estimate to spatial weights. The
terminal bound M is kept separate from the variation bound. -/
namespace BLBC.Sweep.Manuscript
open Classical Finset
noncomputable section
set_option maxHeartbeats 900000
variable {P Q : Finset Pt} {D : SimpleGraph Pt} {i : Pt} {B t Δ L : ℕ}

theorem weighted_top (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P D)
    (hi : i ∈ P) (hQ : BlockerClosed P Q) (hr : ∀ x ∈ Q, X P i < X P x)
    (step : Pt → Pt) (hs : ∀ x ∈ P, ‖step x‖ ≤ Real.sqrt 2 / P.card)
    (ψ : Pt → ℝ) (hn : ∀ x, 0 ≤ ψ x) {M : ℝ} (hM : 0 ≤ M) (ht : ∀ x, ψ x ≤ M)
    {K : ℝ} (hk : 0 ≤ K) (hl : ∀ x y, dist (ψ x) (ψ y) ≤ K * dist x y) :
    let F := fun x => ψ (Submission.mark P (X P) i step (slope P i x))
    (∑ x ∈ Q, F x) ≤ B * (∑ x ∈ Q, if ¬ Visible P i x then F x else 0) +
      B * (1 + (Δ:ℝ)) * (M + K * Real.sqrt 2) := by
  intro F
  rcases Q.eq_empty_or_nonempty with rfl|hne
  · simp; positivity
  obtain ⟨m,a,r,hm,ha',hr'⟩ := enumerate (Q.image (slope P i)) (hne.image _)
  let f (x : Pt) := r (slope P i x)
  let q := Submission.mark P (X P) i step
  let s (j : ℕ) := ψ (q (a j))
  have hf (x) (hx : x ∈ Q) : f x ∈ range (m+1) := mem_range.mpr
    (Nat.lt_succ_of_le (hr' _ (mem_image_of_mem _ hx)).1)
  have hF (x) (hx : x ∈ Q) : F x = s (f x) := by
    unfold s f
    rw [(hr' _ (mem_image_of_mem _ hx)).2]
  have h := Submission.eq_5_5 (m := m) hB hb ha hi hQ (X P) (X_mix P) hr r hm s
    (fun _ _ => hn _)
  have hv : (∑ j ∈ range m, |s (j+1) - s j|) ≤ K * Real.sqrt 2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Submission.eq_5_6 P (X P) i step hs a m ha') hk)
    rw [mul_sum]
    exact sum_le_sum fun j _ => by
      simpa only [s,Real.dist_eq,dist_eq_norm (q _) (q _),q] using hl (q (a (j+1))) (q (a j))
  let G (j) := Q.filter fun x => f x = j
  have hg (j) : (∑ x ∈ G j, F x) = (G j).card * s j := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => (hF x (mem_filter.mp hx).1).trans (congrArg s (mem_filter.mp hx).2)
  have hh (j) : (∑ x ∈ G j, if ¬ Visible P i x then F x else 0) =
      ((G j).filter fun x => ¬ Visible P i x).card * s j := by
    rw [← sum_filter,← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro x hx
    obtain ⟨hx',he⟩ := mem_filter.mp (mem_filter.mp hx).1
    exact (hF x hx').trans (congrArg s he)
  have hp : (0:ℝ) < B := by positivity
  have hd : (∑ x ∈ Q, F x) - B * (∑ x ∈ Q, if ¬ Visible P i x then F x else 0) =
      B * ∑ j ∈ range (m+1), s j * (((G j).card:ℝ)/B -
        ((G j).filter fun x => ¬ Visible P i x).card) := by
    rw [← sum_fiberwise_of_maps_to hf F, ← sum_fiberwise_of_maps_to hf
      (fun x => if ¬ Visible P i x then F x else 0),mul_sum,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [hg j,hh j]
    field_simp
  rw [← sub_le_iff_le_add',hd,mul_assoc (B:ℝ) (1+_)]
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply le_trans h
  exact mul_le_mul_of_nonneg_left (add_le_add (ht _) hv) (by positivity)

end
end BLBC.Sweep.Manuscript

