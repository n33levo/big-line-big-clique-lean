import Audit.Targets
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.ENat.Basic

/-! Page 1 read independently of all the proof modules. The subgraph
and clique are on the subtype of the supplied finite set. The least
threshold is defined in the extended natural numbers, including the
case where there is no finite threshold. -/
namespace Printed
open Classical
noncomputable section
abbrev Point := ℝ × ℝ

def graph (P : Finset Point) : SimpleGraph P where
  Adj u v := u ≠ v ∧ ∀ x ∈ P, x ∉ openSegment ℝ (u : Point) (v : Point)
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [openSegment_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def Theorem11 : Prop :=
  ∀ L k Δ : ℕ, 0 < L → 0 < k → ∃ B : ℕ, ∀ P : Finset Point, B ≤ P.card →
    (∀ A ⊆ P, Collinear ℝ (A : Set Point) → A.card ≤ L) →
    ∀ H : SimpleGraph P, H ≤ graph P → H.maxDegree ≤ Δ →
    ∃ A, (graph P \ H).IsNClique k A

def Works (ℓ k n : ℕ) : Prop :=
  ∀ P : Finset Point, n ≤ P.card →
    (∃ A ⊆ P, A.card = ℓ ∧ Collinear ℝ (A : Set Point)) ∨
    (∃ A ⊆ P, A.card = k ∧
      ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ∀ p ∈ P, p ∉ openSegment ℝ u v)

def N (ℓ k : ℕ) : ℕ∞ := sInf ((fun n : ℕ => (n:ℕ∞)) '' {n | Works ℓ k n})

def Corollary12 : Prop := ∀ ℓ k : ℕ, 2 ≤ ℓ → 2 ≤ k → N ℓ k < ⊤

end
end Printed
