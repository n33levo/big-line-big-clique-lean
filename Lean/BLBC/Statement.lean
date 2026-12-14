import BLBC.Basic

/-!
# Frozen statements (Stage 1)

* `BigLineBigCliqueConjecture` — the unrestricted conjecture of Kára, Pór and Wood, written
  **without any project-specific definitions**, so that it can be audited directly against
  the literature.
* `MainTheorem` — Theorem 1.1 of the manuscript (the strengthened statement with a bounded
  number of deleted visibility edges per vertex), and `MainTheoremUnfolded`, the same
  statement with every auxiliary definition unfolded (`mainTheorem_iff_unfolded`).
* `conjecture_of_mainTheorem` — Corollary 1.2: Theorem 1.1 implies the conjecture.

Faithfulness notes (see also `AUDIT.md`):

* Visibility of `p, q` is relative to the **whole** set `P`: no `r ∈ P` lies on the open
  segment `(p, q)`.  This is the definition of Kára–Pór–Wood.
* "`ℓ` collinear points" means a subset of `P` with exactly `ℓ` elements that is collinear;
  "`k` pairwise visible points" means a subset of `P` with exactly `k` elements, any two
  distinct members of which are visible.
* The plane is `ℝ × ℝ`; only affine notions (open segments, collinearity) are used.
-/

namespace BLBC

/-- **The big-line–big-clique conjecture.**  For all `ℓ, k ≥ 2` there is `N` such that every
set of at least `N` points of the real plane contains `ℓ` collinear points or `k` pairwise
visible points. -/
def BigLineBigCliqueConjecture : Prop :=
  ∀ ℓ k : ℕ, 2 ≤ ℓ → 2 ≤ k → ∃ N : ℕ, ∀ P : Finset (ℝ × ℝ), N ≤ P.card →
    (∃ S ⊆ P, S.card = ℓ ∧ Collinear ℝ (S : Set (ℝ × ℝ))) ∨
    (∃ S ⊆ P, S.card = k ∧
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ r ∈ P, r ∉ openSegment ℝ p q)

/-- **Theorem 1.1** of the manuscript.  (Stated for all natural `L, k, Δ`; the manuscript
assumes `L, k ≥ 1`, and the remaining cases are trivially true.) -/
def MainTheorem : Prop :=
  ∀ L k Δ : ℕ, ∃ B : ℕ, ThmBound L k Δ B

/-- Theorem 1.1 with every auxiliary definition unfolded. -/
def MainTheoremUnfolded : Prop :=
  ∀ L k Δ : ℕ, ∃ B : ℕ, ∀ (P : Finset (ℝ × ℝ)) (Del : SimpleGraph (ℝ × ℝ)),
    B ≤ P.card →
    (∀ S ⊆ P, Collinear ℝ (S : Set (ℝ × ℝ)) → S.card ≤ L) →
    (∀ p ∈ P, ∀ T ⊆ P, (∀ q ∈ T, Del.Adj p q) → T.card ≤ Δ) →
    ∃ S ⊆ P, S.card = k ∧
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (∀ r ∈ P, r ∉ openSegment ℝ p q) ∧ ¬ Del.Adj p q

theorem mainTheorem_iff_unfolded : MainTheorem ↔ MainTheoremUnfolded := by
  unfold MainTheorem MainTheoremUnfolded ThmBound HasClique IsSurvivingClique LineBound
    DegBound Visible
  constructor
  · intro h L k Δ
    obtain ⟨B, hB⟩ := h L k Δ
    refine ⟨B, fun P Del hcard hL hD => ?_⟩
    obtain ⟨S, ⟨hSP, hS⟩, hSk⟩ := hB P Del hcard hL hD
    exact ⟨S, hSP, hSk, hS⟩
  · intro h L k Δ
    obtain ⟨B, hB⟩ := h L k Δ
    refine ⟨B, fun P Del hcard hL hD => ?_⟩
    obtain ⟨S, hSP, hSk, hS⟩ := hB P Del hcard hL hD
    exact ⟨S, ⟨hSP, hS⟩, hSk⟩

/-- If `P` has no `ℓ` collinear points then it has at most `ℓ - 1` points on any line. -/
theorem lineBound_of_no_collinear {P : Finset Pt} {ℓ : ℕ}
    (h : ¬ ∃ S ⊆ P, S.card = ℓ ∧ Collinear ℝ (S : Set Pt)) : LineBound P (ℓ - 1) := by
  intro S hSP hS
  by_contra hlt
  rw [not_le] at hlt
  have hle : ℓ ≤ S.card := by omega
  obtain ⟨S', hS'S, hS'card⟩ := Finset.exists_subset_card_eq hle
  exact h ⟨S', hS'S.trans hSP, hS'card, hS.subset (by exact_mod_cast hS'S)⟩

/-- The empty deletion graph has degree `0`. -/
theorem degBound_bot (P : Finset Pt) : DegBound P ⊥ 0 := by
  intro p _ T _ hT
  rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro q hq
  exact hT q hq

/-- **Corollary 1.2.** Theorem 1.1 implies the big-line–big-clique conjecture, with
`N(ℓ, k) ≤ B(ℓ - 1, k, 0)`. -/
theorem conjecture_of_mainTheorem (h : MainTheorem) : BigLineBigCliqueConjecture := by
  intro ℓ k _ _
  obtain ⟨B, hB⟩ := h (ℓ - 1) k 0
  refine ⟨B, fun P hP => ?_⟩
  by_cases hcol : ∃ S ⊆ P, S.card = ℓ ∧ Collinear ℝ (S : Set (ℝ × ℝ))
  · exact Or.inl hcol
  · right
    obtain ⟨S, ⟨hSP, hS⟩, hSk⟩ :=
      hB P ⊥ hP (lineBound_of_no_collinear hcol) (degBound_bot P)
    exact ⟨S, hSP, hSk, fun p hp q hq hpq => (hS p hp q hq hpq).1⟩


/-! ### Cross-check against an independent formalization -/

/-- A verbatim transcription (auxiliary definitions inlined) of the statement
`Green70.green_70` in the `formal-conjectures` repository of Google DeepMind
(`FormalConjectures/GreensOpenProblems/70.lean`, fetched 13 December 2026).  There `k` counts
collinear points and `ℓ` mutually visible points, and all `k, ℓ` are allowed. -/
def Green70Statement : Prop :=
  ∀ k ℓ : ℕ, ∃ n₀ : ℕ, ∀ P : Finset (ℝ × ℝ), n₀ ≤ P.card →
    (∃ S ⊆ P, S.card = k ∧ Collinear ℝ (S : Set (ℝ × ℝ))) ∨
    (∃ S ⊆ P, S.card = ℓ ∧
      (S : Set (ℝ × ℝ)).Pairwise (fun u v => ∀ w ∈ P, w ∉ openSegment ℝ u v))

theorem collinear_of_card_le_one {S : Finset Pt} (h : S.card ≤ 1) :
    Collinear ℝ (S : Set Pt) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
  · rw [Finset.card_eq_zero.1 h0, Finset.coe_empty]
    exact collinear_empty ℝ Pt
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
    rw [Finset.coe_singleton]
    exact collinear_singleton ℝ a

/-- **Faithfulness check.**  The frozen conjecture is equivalent to the independent
formalization `Green70Statement`. -/
theorem conjecture_iff_green70 : BigLineBigCliqueConjecture ↔ Green70Statement := by
  constructor
  · intro h k ℓ
    by_cases hk : k ≤ 1
    · refine ⟨k, fun P hP => Or.inl ?_⟩
      obtain ⟨S, hSP, hS⟩ := Finset.exists_subset_card_eq hP
      exact ⟨S, hSP, hS, collinear_of_card_le_one (hS ▸ hk)⟩
    by_cases hℓ : ℓ ≤ 1
    · refine ⟨ℓ, fun P hP => Or.inr ?_⟩
      obtain ⟨S, hSP, hS⟩ := Finset.exists_subset_card_eq hP
      refine ⟨S, hSP, hS, fun u hu v hv huv => absurd ?_ huv⟩
      exact Finset.card_le_one.1 (hS ▸ hℓ) u hu v hv
    obtain ⟨N, hN⟩ := h k ℓ (by omega) (by omega)
    refine ⟨N, fun P hP => ?_⟩
    rcases hN P hP with hcol | ⟨S, hSP, hS, hvis⟩
    · exact Or.inl hcol
    · exact Or.inr ⟨S, hSP, hS, fun u hu v hv huv => hvis u hu v hv huv⟩
  · intro h ℓ k _ _
    obtain ⟨n₀, hn₀⟩ := h ℓ k
    refine ⟨n₀, fun P hP => ?_⟩
    rcases hn₀ P hP with hcol | ⟨S, hSP, hS, hvis⟩
    · exact Or.inl hcol
    · exact Or.inr ⟨S, hSP, hS, fun u hu v hv huv => hvis hu hv huv⟩

end BLBC
