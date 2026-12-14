import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Targets elaborated in a Mathlib-only environment

These propositions use no vocabulary from the proof library. In each case
the threshold precedes the input set. Every possible blocker is tested in
the entire input set.
-/
namespace VerificationTargets

def Strengthened : Prop :=
  ∀ L k Δ : ℕ, ∃ B : ℕ, ∀ (P : Finset (ℝ × ℝ)) (D : SimpleGraph (ℝ × ℝ)),
    B ≤ P.card →
    (∀ T ⊆ P, Collinear ℝ (T : Set (ℝ × ℝ)) → T.card ≤ L) →
    (∀ x ∈ P, ∀ T ⊆ P, (∀ y ∈ T, D.Adj x y) → T.card ≤ Δ) →
    ∃ C ⊆ P, C.card = k ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
        (∀ z ∈ P, z ∉ openSegment ℝ x y) ∧ ¬D.Adj x y

def Conjecture : Prop :=
  ∀ ℓ k : ℕ, 2 ≤ ℓ → 2 ≤ k → ∃ N : ℕ, ∀ P : Finset (ℝ × ℝ), N ≤ P.card →
    (∃ T ⊆ P, T.card = ℓ ∧ Collinear ℝ (T : Set (ℝ × ℝ))) ∨
    (∃ C ⊆ P, C.card = k ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ z ∈ P, z ∉ openSegment ℝ x y)

def Green70 : Prop :=
  ∀ k ℓ : ℕ, ∃ N : ℕ, ∀ P : Finset (ℝ × ℝ), N ≤ P.card →
    (∃ T ⊆ P, T.card = k ∧ Collinear ℝ (T : Set (ℝ × ℝ))) ∨
    (∃ C ⊆ P, C.card = ℓ ∧
      (C : Set (ℝ × ℝ)).Pairwise (fun x y => ∀ z ∈ P, z ∉ openSegment ℝ x y))

end VerificationTargets
