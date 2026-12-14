import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Basic definitions

This file fixes the vocabulary of the manuscript
*The big-line–big-clique conjecture and projective rigidity* (Section 1–2).

All notions are *affine*: open segments and collinearity.  We model the plane as `ℝ × ℝ`.
(Mathlib equips `ℝ × ℝ` with the sup norm, but no definition below depends on a norm.)

Design choices made to keep the statements easy to audit:

* Visibility is always taken **relative to the whole point set** `P`
  (`Visible P p q`), never relative to a sub-configuration.
* The deleted-edge graph `Del` is an arbitrary `SimpleGraph` on the plane; only its
  edges between points of `P` matter.  `DegBound P Del Δ` says that every point of `P`
  has at most `Δ` `Del`-neighbours in `P`.  This is equivalent to the manuscript's
  "deleting a set of edges of maximum degree at most `Δ` from `G(P)`" (intersect `Del`
  with the visibility graph in one direction, take the deleted edge set as `Del` in the
  other).
* No decidability instances appear in any definition.
-/

namespace BLBC

/-- Points of the real plane. -/
abbrev Pt := ℝ × ℝ

/-- `p` and `q` are *visible* with respect to the finite point set `P`:
no point of `P` lies on the open segment `(p, q)`. -/
def Visible (P : Finset Pt) (p q : Pt) : Prop :=
  ∀ r ∈ P, r ∉ openSegment ℝ p q

/-- `P` has at most `L` points on any line. -/
def LineBound (P : Finset Pt) (L : ℕ) : Prop :=
  ∀ S ⊆ P, Collinear ℝ (S : Set Pt) → S.card ≤ L

/-- Every point of `P` has at most `Δ` neighbours in `P` for the graph `Del`
(the graph of deleted edges). -/
def DegBound (P : Finset Pt) (Del : SimpleGraph Pt) (Δ : ℕ) : Prop :=
  ∀ p ∈ P, ∀ T ⊆ P, (∀ q ∈ T, Del.Adj p q) → T.card ≤ Δ

/-- `S` is a clique of the *surviving* graph of `(P, Del)`: a subset of `P` whose distinct
members are pairwise visible (relative to `P`) and not joined by a deleted edge. -/
def IsSurvivingClique (P : Finset Pt) (Del : SimpleGraph Pt) (S : Finset Pt) : Prop :=
  S ⊆ P ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Visible P p q ∧ ¬ Del.Adj p q

/-- The surviving graph of `(P, Del)` contains a `K_k`. -/
def HasClique (P : Finset Pt) (Del : SimpleGraph Pt) (k : ℕ) : Prop :=
  ∃ S, IsSurvivingClique P Del S ∧ S.card = k

/-- `B` is a valid threshold in Theorem 1.1 for the parameters `(L, k, Δ)`. -/
def ThmBound (L k Δ B : ℕ) : Prop :=
  ∀ (P : Finset Pt) (Del : SimpleGraph Pt),
    B ≤ P.card → LineBound P L → DegBound P Del Δ → HasClique P Del k

/-- The inductive hypothesis `(1.2)` of the manuscript at clique size `t`:
Theorem 1.1 holds at clique size `t` for **every** line bound and deletion bound. -/
def Pred (t : ℕ) : Prop :=
  ∀ L Δ : ℕ, ∃ B : ℕ, ThmBound L t Δ B

/-- A configuration is *admissible* for `(L, t, Δ)` (Section 1.1): line bound `L`, deleted
edges of maximum degree at most `Δ`, and no surviving `K_{t+1}`. -/
def Admissible (L t Δ : ℕ) (P : Finset Pt) (Del : SimpleGraph Pt) : Prop :=
  LineBound P L ∧ DegBound P Del Δ ∧ ¬ HasClique P Del (t + 1)

/-- `Q ⊆ P` retains every blocker (in `P`) of each of its pairs. -/
def BlockerClosed (P Q : Finset Pt) : Prop :=
  Q ⊆ P ∧ ∀ p ∈ Q, ∀ q ∈ Q, ∀ r ∈ P, r ∈ openSegment ℝ p q → r ∈ Q

/-- A *convex restriction* of `P`: the intersection of `P` with a convex region. -/
def ConvexRestriction (P Q : Finset Pt) : Prop :=
  Q ⊆ P ∧ ∃ C : Set Pt, Convex ℝ C ∧ ∀ x ∈ P, x ∈ Q ↔ x ∈ C

/-! ### Infinitesimal motions (Section 2) -/

/-- The `2 × 2` determinant `det(u, v)`. -/
def det2 (u v : Pt) : ℝ := u.1 * v.2 - u.2 * v.1

/-- `w` is an (infinitesimal) *motion* of `P`: equation `(2.1)` holds for every collinear
triple `p_s = (1-θ) p_i + θ p_j`, `0 < θ < 1`, of points of `P`. -/
def IsMotion (P : Finset Pt) (w : Pt → Pt) : Prop :=
  ∀ i ∈ P, ∀ j ∈ P, ∀ s ∈ P, ∀ θ : ℝ, 0 < θ → θ < 1 → s = (1 - θ) • i + θ • j →
    det2 (j - i) (w s - (1 - θ) • w i - θ • w j) = 0

/-- The infinitesimal projective field `(2.2)`, `w(p) = d + A p + (e ⬝ p) p`,
with `d = (d₁, d₂)`, `A = [[a₁₁, a₁₂], [a₂₁, a₂₂]]`, `e = (e₁, e₂)`. -/
def projField (d₁ d₂ a₁₁ a₁₂ a₂₁ a₂₂ e₁ e₂ : ℝ) (p : Pt) : Pt :=
  (d₁ + a₁₁ * p.1 + a₁₂ * p.2 + (e₁ * p.1 + e₂ * p.2) * p.1,
   d₂ + a₂₁ * p.1 + a₂₂ * p.2 + (e₁ * p.1 + e₂ * p.2) * p.2)

/-- `w` agrees on `P` with an infinitesimal projective field. -/
def IsProjectiveOn (P : Finset Pt) (w : Pt → Pt) : Prop :=
  ∃ d₁ d₂ a₁₁ a₁₂ a₂₁ a₂₂ e₁ e₂ : ℝ, ∀ p ∈ P, w p = projField d₁ d₂ a₁₁ a₁₂ a₂₁ a₂₂ e₁ e₂ p

/-- `P` is (infinitesimally, projectively) *rigid*: every motion is projective on `P`. -/
def Rigid (P : Finset Pt) : Prop :=
  ∀ w : Pt → Pt, IsMotion P w → IsProjectiveOn P w

end BLBC
