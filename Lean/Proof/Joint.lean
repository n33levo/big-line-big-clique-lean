import Proof.Cell
import BLBC.Section8.Lemma81

/-! Joint realization of the three counting measures and strict
ordering of the two sides at every triple. -/
namespace BLBC.Sweep.Local.AsWritten
open Classical MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1700000


variable {ω : Process} {L : ℕ} {m : ProbabilityMeasure Pt} {Q : Set Pt}
  {A : ℕ → Finset Pt} {D : ℕ → SimpleGraph Pt} {v : ℕ → Pt → Pt}
  {ξ : Measure ℝ}

def Joint (L : ℕ) (Q : Set Pt) (A : ℕ → Finset Pt) (D : ℕ → SimpleGraph Pt)
    (v : ℕ → Pt → Pt) (ω : Process) :=
  Realized Q A D v ω ∧ CellBound ω L ∧ Projections ω L ∧
  (∀ h k, k < size ω h → atSlot ω h k ∈ hiddenSet → TripleOrder (tripleLoc (atSlot ω h k)).2) ∧
  ∃ (j : ℕ → ℕ) (q : ℕ → Pt), Tendsto j atTop atTop ∧ (∀ n, q n ∈ Q) ∧
    Tendsto (fun n => raw (A (j n)) (D (j n)) (v (j n)) (q n)) atTop (𝓝 ω) ∧
    ThreeLimits (fun n => counting (raw (A (j n)) (D (j n)) (v (j n)) (q n))) (counting ω)

theorem joint (hs : ∀ n, ∀ x ∈ A n, x ∈ square) (hl : ∀ n, LineBound (A n) L)
    (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (0:ℝ) 1) (hw : validLists ω) (hp : properMarks ξ ω)
    (hr : Realized Q A D v ω) : Joint L Q A D v ω := by
  obtain ⟨j,q,hj,hq,ht,_⟩ := id hr
  have hf : finiteLists ω := fun g => ⟨size ω g, fun h => (lt_irrefl _) ((hw _ _).mp h)⟩
  have hc := cell_bound (A := A ∘ j) (D := D ∘ j) (v := v ∘ j) (q := q)
    (fun _ => hs _) (fun _ => hl _) hw ht
  have hpr := projection_bounds hw hc
  refine ⟨hr,hc,hpr,every_triple hw (ordered_triples hξ hw hp hpr),j,q,hj,hq,ht,
    three_limits ?_⟩
  intro F hF hK
  exact vague (A := A ∘ j) (D := D ∘ j) (v := v ∘ j) (q := q) ht hf hF hK

end
end BLBC.Sweep.Local.AsWritten
