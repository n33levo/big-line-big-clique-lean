import Submission.Route
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Pigeonhole

/-! # The submitted page 1, with graphs on precisely the vertex set P. -/
namespace BLBC.Submission
open Classical

def visibilityGraph (P : Finset (ℝ × ℝ)) : SimpleGraph P where
  Adj x y := x ≠ y ∧ ∀ z ∈ P, z ∉ openSegment ℝ x.val y.val
  symm := ⟨fun x y h => ⟨Ne.symm h.1, by rw [openSegment_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Theorem 1.1 in the notation of the submission, including the deletion
subgraph and its maximum degree, and a clique in the graph difference. -/
def PageOne : Prop :=
  ∀ L k Δ : ℕ, 0 < L → 0 < k → ∃ B : ℕ, ∀ (P : Finset (ℝ × ℝ)), B ≤ P.card →
    (∀ S ⊆ P, Collinear ℝ (S : Set (ℝ × ℝ)) → S.card ≤ L) →
    ∀ D : SimpleGraph P, D ≤ visibilityGraph P → D.maxDegree ≤ Δ →
    ∃ C, (visibilityGraph P \ D).IsNClique k C

private lemma card_on {P S : Finset Pt} (hs : S ⊆ P) :
    (S.subtype (· ∈ P)).card = S.card := by
  rw [Finset.card_subtype, Finset.filter_true_of_mem (fun _ h => hs h)]

theorem page_one_of_main (h : MainTheorem) : PageOne := by
  intro L k Δ _ _
  obtain ⟨B,hB⟩ := h L k Δ
  refine ⟨B, fun P hn hL D _ hd => ?_⟩
  let e : P ↪ Pt := ⟨Subtype.val, Subtype.val_injective⟩
  have deg : DegBound P (D.map e) Δ := by
    intro p hp T ht hall
    let x : P := ⟨p,hp⟩
    have hsub : T.subtype (· ∈ P) ⊆ D.neighborFinset x := by
      intro y hy
      exact (D.mem_neighborFinset x y).mpr
        ((SimpleGraph.map_adj_apply (f := e)).mp (hall y.val (Finset.mem_subtype.mp hy)))
    rw [← card_on ht]
    exact (Finset.card_le_card hsub).trans
      ((D.card_neighborFinset_eq_degree x).le.trans ((D.degree_le_maxDegree x).trans hd))
  obtain ⟨S,⟨hs,hvis⟩,hk⟩ := hB P (D.map e) hn hL deg
  refine ⟨S.subtype (· ∈ P), ?_, (card_on hs).trans hk⟩
  intro x hx y hy hxy
  obtain ⟨hv,hne⟩ := hvis x.val (Finset.mem_subtype.mp hx) y.val
    (Finset.mem_subtype.mp hy) (fun h => hxy (Subtype.ext h))
  exact (SimpleGraph.sdiff_adj _ _ _ _).mpr
    ⟨⟨hxy,hv⟩,fun a => hne ((SimpleGraph.map_adj_apply (f := e)).mpr a)⟩

theorem page_one : PageOne := page_one_of_main theorem_1_1

/-- The greedy colouring step used in the converse on page 1. -/
private theorem colour {P : Finset Pt} {D : SimpleGraph Pt} {Δ : ℕ}
    (hd : DegBound P D Δ) (S : Finset Pt) (hs : S ⊆ P) :
    ∃ c : Pt → Fin (Δ+1), ∀ x ∈ S, ∀ y ∈ S, D.Adj x y → c x ≠ c y := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert x S hx ih =>
    have hs' : S ⊆ P := (Finset.subset_insert _ _).trans hs
    obtain ⟨c,hc⟩ := ih hs'
    let T := S.filter (D.Adj x)
    have ht : T.card ≤ Δ := hd x (hs (Finset.mem_insert_self _ _)) T
      ((Finset.filter_subset _ _).trans hs') (fun _ h => (Finset.mem_filter.mp h).2)
    have hlt : (T.image c).card < (Finset.univ : Finset (Fin (Δ+1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le (Finset.card_image_le.trans ht)
    obtain ⟨d,_,hd'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hnew (y : Pt) (hy : y ∈ S) (ha : D.Adj x y) : d ≠ c y :=
      fun h => hd' (Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,ha⟩,h.symm⟩)
    refine ⟨fun y => if y = x then d else c y, fun u hu v hv h => ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | hsU <;>
      rcases Finset.mem_insert.mp hv with rfl | hsV
    · exact (h.ne rfl).elim
    · simpa [h.ne.symm] using hnew v hsV h
    · simpa [h.ne] using (hnew u hsU h.symm).symm
    · have hu' : u ≠ x := fun he => hx (he ▸ hsU)
      have hv' : v ≠ x := fun he => hx (he ▸ hsV)
      simpa [hu',hv'] using hc u hsU v hsV h

/-- This separate implication is independent of the proof of Theorem 1.1. -/
theorem converse (h : BigLineBigCliqueConjecture) : MainTheorem := by
  intro L k Δ
  by_cases hl : L ≤ 1
  · exact ⟨2, thmBound_of_lineBound_le_one hl⟩
  match k with
  | 0 => exact pred_zero L Δ
  | 1 => exact pred_one L Δ
  | k+2 =>
    obtain ⟨N,hN⟩ := h (L+1) ((k+1)*(Δ+1)+1) (by omega)
      (Nat.succ_le_succ (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos Δ)))
    refine ⟨N, fun P D hn hL hd => ?_⟩
    rcases hN P hn with ⟨T,ht,hc,hcol⟩ | ⟨S,hs,hc,hvis⟩
    · have := hL T ht hcol
      omega
    obtain ⟨c,hc'⟩ := colour hd S hs
    have hlt : (Finset.univ : Finset (Fin (Δ+1))).card * (k+1) < S.card := by
      rw [Finset.card_univ, Fintype.card_fin, Nat.mul_comm, hc]
      omega
    obtain ⟨d,_,hbig⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (fun x _ => Finset.mem_univ (c x)) hlt
    obtain ⟨C,hC,hsize⟩ := Finset.exists_subset_card_eq (show k+2 ≤ _ from hbig)
    refine ⟨C, ⟨(hC.trans (Finset.filter_subset _ _)).trans hs, ?_⟩, hsize⟩
    intro x hx y hy hxy
    obtain ⟨hx',he⟩ := Finset.mem_filter.mp (hC hx)
    obtain ⟨hy',hf⟩ := Finset.mem_filter.mp (hC hy)
    exact ⟨hvis x hx' y hy' hxy, fun ha => hc' x hx' y hy' ha (he.trans hf.symm)⟩

end BLBC.Submission
