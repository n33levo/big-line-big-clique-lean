import BLBC.Statement
import BLBC.BaseCases

/-!
# The inductive skeleton of the proof (Section 1.1 + "Plan of proof")

The manuscript argues by induction on the clique size `k`, simultaneously for all line bounds
`L` and deletion bounds `Δ`.  At a first failure `k = t + 1` (so `Pred t` holds, `t ≥ 2`, and
for some `L ≥ 2, Δ` there are arbitrarily large admissible configurations):

* **Lemma 2.2** produces arbitrarily large *nonrigid* admissible configurations;
* **Sections 4–10** derive a contradiction from such a sequence.

This file states those two steps precisely (`Lemma22Statement`, `Sections4to10Statement`) and
proves, **without any unproved assumption**, that together with the base cases they imply
Theorem 1.1 and hence the conjecture.

These two statements are hypotheses of `mainTheorem_of_remaining`.
`BLBC.Lemma22.Main` proves the first, and `BLBC.Conditional` applies it.
`BLBC.Verified` proves the contradiction as `sections4to10_verified`.
`remaining_of_mainTheorem` proves the converse implication.
-/

namespace BLBC

/-- There are admissible configurations of every size. -/
def UnboundedAdmissible (L t Δ : ℕ) : Prop :=
  ∀ N : ℕ, ∃ (P : Finset Pt) (Del : SimpleGraph Pt), Admissible L t Δ P Del ∧ N ≤ P.card

/-- There are nonrigid admissible configurations of every size. -/
def UnboundedNonrigid (L t Δ : ℕ) : Prop :=
  ∀ N : ℕ, ∃ (P : Finset Pt) (Del : SimpleGraph Pt),
    Admissible L t Δ P Del ∧ ¬ Rigid P ∧ N ≤ P.card

/-- **Statement of Lemma 2.2** (under the standing hypotheses `t ≥ 2`, `L ≥ 2`, `Pred t`):
arbitrarily large admissible configurations yield arbitrarily large nonrigid ones.
Proved as `lemma_2_2` in `BLBC.Lemma22.Main`. -/
def Lemma22Statement (t L Δ : ℕ) : Prop :=
  UnboundedAdmissible L t Δ → UnboundedNonrigid L t Δ

/-- **The combined content of Sections 4–10** (under the standing hypotheses `t ≥ 2`, `L ≥ 2`,
`Pred t`): there is no sequence of nonrigid admissible configurations of unbounded size.
Proved as `sections4to10_verified` in `BLBC.Verified`. -/
def Sections4to10Statement (t L Δ : ℕ) : Prop :=
  ¬ UnboundedNonrigid L t Δ

/-- With at most one point on any line, a configuration has at most one point. -/
theorem card_le_one_of_lineBound {P : Finset Pt} {L : ℕ} (hL : LineBound P L) (hL1 : L ≤ 1) :
    P.card ≤ 1 := by
  by_contra h
  rw [not_le] at h
  obtain ⟨S, hSP, hS2⟩ := Finset.exists_subset_card_eq (show 2 ≤ P.card by omega)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hS2
  have hcol : Collinear ℝ (({a, b} : Finset Pt) : Set Pt) := by
    rw [Finset.coe_pair]; exact collinear_pair ℝ a b
  have := hL _ hSP hcol
  omega

theorem thmBound_of_lineBound_le_one {L k Δ : ℕ} (hL1 : L ≤ 1) : ThmBound L k Δ 2 := by
  intro P Del hcard hL _
  have := card_le_one_of_lineBound hL hL1
  omega

/-- **The induction of Section 1.1.**  Lemma 2.2 and Sections 4–10 imply Theorem 1.1. -/
theorem mainTheorem_of_remaining
    (h22 : ∀ t L Δ : ℕ, 2 ≤ t → 2 ≤ L → Pred t → Lemma22Statement t L Δ)
    (hcore : ∀ t L Δ : ℕ, 2 ≤ t → 2 ≤ L → Pred t → Sections4to10Statement t L Δ) :
    MainTheorem := by
  have hpred : ∀ k, Pred k := by
    intro k
    induction k with
    | zero => exact pred_zero
    | succ t ih =>
      rcases Nat.lt_or_ge t 2 with ht | ht
      · interval_cases t
        · exact pred_one
        · exact pred_two
      · intro L Δ
        by_cases hL : L ≤ 1
        · exact ⟨2, thmBound_of_lineBound_le_one hL⟩
        · by_contra hfail
          push Not at hfail
          have hunb : UnboundedAdmissible L t Δ := by
            intro N
            have h := hfail N
            unfold ThmBound at h
            push Not at h
            obtain ⟨P, Del, hN, hLP, hDP, hno⟩ := h
            exact ⟨P, Del, ⟨hLP, hDP, hno⟩, hN⟩
          exact hcore t L Δ ht (by omega) ih (h22 t L Δ ht (by omega) ih hunb)
  exact fun L k Δ => hpred k L Δ

/-- **Conditional form of Corollary 1.2.** -/
theorem conjecture_of_remaining
    (h22 : ∀ t L Δ : ℕ, 2 ≤ t → 2 ≤ L → Pred t → Lemma22Statement t L Δ)
    (hcore : ∀ t L Δ : ℕ, 2 ≤ t → 2 ≤ L → Pred t → Sections4to10Statement t L Δ) :
    BigLineBigCliqueConjecture :=
  conjecture_of_mainTheorem (mainTheorem_of_remaining h22 hcore)

/-- Conversely, Theorem 1.1 implies both remaining statements (for all parameters).  Hence the
two hypotheses of `mainTheorem_of_remaining` are, jointly, *equivalent* to Theorem 1.1: all
of the mathematical difficulty is in them. -/
theorem remaining_of_mainTheorem (h : MainTheorem) :
    (∀ t L Δ : ℕ, Lemma22Statement t L Δ) ∧ (∀ t L Δ : ℕ, Sections4to10Statement t L Δ) := by
  have hbound : ∀ t L Δ : ℕ, ¬ UnboundedAdmissible L t Δ := by
    intro t L Δ hunb
    obtain ⟨B, hB⟩ := h L (t + 1) Δ
    obtain ⟨P, Del, ⟨hLP, hDP, hno⟩, hN⟩ := hunb B
    exact hno (hB P Del hN hLP hDP)
  refine ⟨fun t L Δ hunb => absurd hunb (hbound t L Δ), fun t L Δ hnr => ?_⟩
  apply hbound t L Δ
  intro N
  obtain ⟨P, Del, hadm, -, hN⟩ := hnr N
  exact ⟨P, Del, hadm, hN⟩

end BLBC
