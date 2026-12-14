import Submission.Weights
import Manuscript.Strips

/-! Lemma 5.1 applied to the actual sorted list of distinct event slopes.
The test may include a spatial rescaling, as in §11. -/
namespace BLBC.Sweep.Manuscript
open Classical Finset
open scoped NNReal
noncomputable section
set_option maxHeartbeats 900000
variable {P Q : Finset Pt} {D : SimpleGraph Pt} {i : Pt} {B t Δ L : ℕ}

theorem enumerate (S : Finset ℝ) (h : S.Nonempty) :
    ∃ (m : ℕ) (a : ℕ → ℝ) (r : ℝ → ℕ), Monotone r ∧
      (∀ j < m, a j ≤ a (j+1)) ∧ ∀ x ∈ S, r x ≤ m ∧ a (r x) = x := by
  let m := S.card - 1
  have he : S.card = m+1 := by have := card_pos.mpr h; unfold m; omega
  let e := S.orderIsoOfFin he
  let r (x : ℝ) := (univ.filter fun j => (e j : ℝ) ≤ x).sup Fin.val
  let a (n : ℕ) := (e ⟨min n m,by omega⟩ : ℝ)
  refine ⟨m,a,r,?_,?_,?_⟩
  · intro x y hxy
    apply Finset.sup_le
    intro j hj
    exact le_sup (f := Fin.val) (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.trans hxy⟩)
  · intro j hj
    exact e.monotone (show (⟨min j m,by omega⟩ : Fin (m+1)) ≤ ⟨min (j+1) m,by omega⟩
      from Fin.mk_le_mk.mpr (by omega))
  intro x hx
  obtain ⟨j,hj⟩ := e.surjective ⟨x,hx⟩
  have hj' : (e j : ℝ) = x := congrArg Subtype.val hj
  have hr : r x = j.val := by
    apply le_antisymm
    · apply Finset.sup_le
      intro k hk
      have hk' : e k ≤ e j := show (e k : ℝ) ≤ (e j : ℝ) from (mem_filter.mp hk).2.trans_eq hj'.symm
      exact e.le_iff_le.mp hk'
    · exact le_sup (f := Fin.val) (mem_filter.mpr ⟨mem_univ _,hj'.le⟩)
  rw [hr]
  refine ⟨by omega,?_⟩
  exact (congrArg (fun k => (e k : ℝ)) (show (⟨min j.val m,by omega⟩ : Fin (m+1)) = j
    from Fin.ext (by simp [Nat.min_eq_left (show j.val ≤ m by omega)]))).trans hj'

theorem weighted (hB : ThmBound L t Δ B) (hb : 0 < B) (ha : Admissible L t Δ P D)
    (hi : i ∈ P) (hQ : BlockerClosed P Q) (hr : ∀ x ∈ Q, X P i < X P x)
    (step : Pt → Pt) (hs : ∀ x ∈ P, ‖step x‖ ≤ Real.sqrt 2 / P.card)
    (ψ : Pt → ℝ) (hn : ∀ x, 0 ≤ ψ x) (ht : ∀ x, ψ x ≤ 1)
    {K : ℝ} (hk : 0 ≤ K) (hl : ∀ x y, dist (ψ x) (ψ y) ≤ K * dist x y) :
    let F := fun x => ψ (Submission.mark P (X P) i step (slope P i x))
    (∑ x ∈ Q, F x) ≤ B * (∑ x ∈ Q, if ¬ Visible P i x then F x else 0) +
      B * (1 + (Δ:ℝ)) * (1 + K * Real.sqrt 2) := by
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
