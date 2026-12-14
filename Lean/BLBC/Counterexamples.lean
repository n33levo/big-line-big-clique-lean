import BLBC.Statement
import BLBC.BaseCases

/-!
# Counterexample sequences

The first-failure argument uses arbitrarily large admissible configurations
and the nonrigid configurations supplied by the finite-field reduction.
The induction and final contradiction are in `Proof.Final`.
-/

namespace BLBC

/-- There are admissible configurations of every size. -/
def UnboundedAdmissible (L t Δ : ℕ) : Prop :=
  ∀ N : ℕ, ∃ (P : Finset Pt) (Del : SimpleGraph Pt), Admissible L t Δ P Del ∧ N ≤ P.card

/-- There are nonrigid admissible configurations of every size. -/
def UnboundedNonrigid (L t Δ : ℕ) : Prop :=
  ∀ N : ℕ, ∃ (P : Finset Pt) (Del : SimpleGraph Pt),
    Admissible L t Δ P Del ∧ ¬ Rigid P ∧ N ≤ P.card

/-- The finite-field reduction in Lemma 3.3. -/
def Lemma22Statement (t L Δ : ℕ) : Prop :=
  UnboundedAdmissible L t Δ → UnboundedNonrigid L t Δ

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


end BLBC
