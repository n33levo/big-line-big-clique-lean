import BLBC.Section7.Lipschitz
import BLBC.Section7.MeanLaw

/-!
# Physical cuts are path vertices, including at ties
-/
namespace BLBC.Sweep.Second
open Classical Finset BoundedContinuousFunction
noncomputable section

variable {P : Finset Pt} {i j : Pt} {x : Pt}

def cutVector (p : Pt) (i : Pt) : ℝ := if i.2 < line p i.1 then 1 else 0

lemma cut_box (P : Finset Pt) (p : Pt) : Box P (cutVector p) := by
  intro i _
  unfold cutVector
  split <;> simp

lemma cut_weight (p : Pt) (f : ℝ →ᵇ ℝ) :
    weighted P (cutVector p) (f ∘ Prod.fst) = prefixSum P p f := by
  simp only [weighted,cutVector,prefixSum,summand,Function.comp_apply,ite_mul,one_mul,zero_mul]

lemma cut_point (hs : ∀ p ∈ P, p ∈ square) (p : Pt) :
    point P (cutVector p) = vertex P p := by
  rw [vertex,← cut_weight,← cut_weight]
  apply Prod.ext
  · simp [point,weighted]
  · exact congrArg (· / (P.card:ℝ)) (sum_congr rfl fun k hk =>
      congrArg (cutVector p k * ·) (clip_eq (hs k hk).1).symm)

theorem cell_distance (hs : ∀ p ∈ P, p ∈ square) {L : ℕ} (hL : LineBound P L)
    (hx : x ∈ cell P i j) : dist x (origin P i j) ≤ L / (P.card:ℝ) := by
  obtain ⟨c,hc,rfl⟩ := hx
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
  constructor
  · simpa only [weighted,origin,point,mul_one] using
      hc.weight_bound hL (C := 1) (f := fun _ => 1) zero_le_one (by simp)
  · simpa only [weighted,origin,point,mul_one] using
      hc.weight_bound hL (C := 1) (f := Prod.fst) zero_le_one (fun k hk => by
        rw [abs_of_nonneg (hs _ hk).1.1]; exact (hs _ hk).1.2)

variable (hx : Set.InjOn Prod.fst (P : Set Pt))
include hx

lemma cut_greedy (p : Pt) :
    Greedy P (score P (toLex (p.2,toLex (0,0)))) (cutVector p) := by
  intro i _ j _ h hij
  have he : intercept P p.2 i ≤ intercept P p.2 j := by
    rcases Prod.Lex.toLex_lt_toLex.mp h with e | e
    · exact le_of_lt e
    · exact le_of_eq e.1
  unfold intercept at he
  rw [X_true hx,X_true hx] at he
  unfold cutVector line at *
  split at hij
  · exact ite_eq_left (by linarith)
  · simp at hij

lemma cut_tile (hn : 2 ≤ P.card) (p : Pt) : ∃ i j, OnTile P i j (cutVector p) := by
  obtain ⟨k,hk,hc⟩ := cut_exists (card_pos.mp (by omega)) (cut_box P p) (cut_greedy hx p)
  exact hc.to_tile hn hk (cut_box P p)

theorem vertex_path (hs : ∀ p ∈ P, p ∈ square) (hn : 2 ≤ P.card) (p : Pt) :
    vertex P p ∈ polygon P ∧ ∀ f : ℝ →ᵇ ℝ, potential P f (vertex P p) = prefixSum P p f := by
  obtain ⟨i,j,h⟩ := cut_tile hx hn p
  refine ⟨⟨_,cut_box _ _,cut_point hs p⟩,fun f => ?_⟩
  rw [← cut_point hs,potential_eq hx h,cut_weight]

lemma join_cut (i j : Pt) :
    origin P i j = point P (cutVector (joinLine i j)) := by
  apply point_eq
  intro k hk
  have h : k ∈ below P i j ↔ k.2 < line (joinLine i j) k.1 := by
    simp only [below,mem_filter,hk,true_and,intercept,slope,X_true hx,line,joinLine]
    constructor <;> intro h <;> linarith
  simp only [cutVector,h]

theorem pair_origin (hs : ∀ p ∈ P, p ∈ square) (w : Pt → Pt) (i j : Pt) :
    pairAt P w (i,j) = (origin P i j,(i.1,w i),(j.1,w j)) := by
  rw [join_cut hx,cut_point hs]
  rfl

end
end BLBC.Sweep.Second
