import BLBC.Section9.Transfer

/-!
# Adjacent abscissa groups in §12
-/
namespace BLBC.Sweep.Layers.Manuscript
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open Local Second

/-- No intervening abscissa in S. The labels in either group can repeat. -/
def Adjacent (S : Finset Pt) (x : Pt → ℝ) (u v : ℝ) : Prop :=
  u ≠ v ∧ ∀ k ∈ S, ¬ ((u < x k ∧ x k < v) ∨ (v < x k ∧ x k < u))

theorem adjacent_survive {P S : Finset Pt} {D : SimpleGraph Pt} {x H V : Pt → ℝ}
    (hc : BlockerClosed P S)
    (hnd : ∀ i ∈ S, ∀ j ∈ S, x i ≠ x j → ¬ D.Adj i j)
    (hopen : ∀ i ∈ S, ∀ j ∈ S, x i ≠ x j → ∀ k ∈ P, k ∈ openSegment ℝ i j →
      ((x k,H k,V k) : Pt3) ∈ openSegment ℝ ((x i,H i,V i) : Pt3) (x j,H j,V j))
    {u v : ℝ} (had : Adjacent S x u v)
    (i : Pt) (hi : i ∈ S) (ei : x i = u) (j : Pt) (hj : j ∈ S) (ej : x j = v) :
    Visible P i j ∧ ¬ D.Adj i j := by
  subst u v
  refine ⟨?_, hnd i hi j hj had.1⟩
  intro k hk h
  obtain ⟨z,hz,hz',heq,_,_⟩ := mem_openSegment3 (hopen i hi j hj had.1 k hk h)
  change x k = (1-z)*x i + z*x j at heq
  apply had.2 k (hc.2 i hi j hj k hk h)
  rcases lt_or_gt_of_ne had.1 with hl | hl
  · left
    constructor <;> nlinarith
  · right
    constructor <;> nlinarith

theorem adjacent_exists {S : Finset Pt} {x : Pt → ℝ} {u : ℝ}
    (hj : (S.filter fun j => x j ≠ u).Nonempty) :
    ∃ p ∈ S, Adjacent S x (x p) u := by
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image _ (fun j => |x j-u|) hj
  obtain ⟨hp',hpi⟩ := mem_filter.mp hp
  refine ⟨p,hp',hpi,?_⟩
  intro k hk h
  have hle := hmin k (mem_filter.mpr ⟨hk, by rcases h with h | h <;> exact (by dsimp; linarith)⟩)
  exact (abs_lt.mpr (by
    have h₁ := le_abs_self (x p-u)
    have h₂ := neg_le_abs (x p-u)
    rcases h with h | h <;> constructor <;> linarith)).not_ge hle


end
end BLBC.Sweep.Layers.Manuscript
