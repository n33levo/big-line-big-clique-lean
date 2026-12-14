import BLBC.Lemma22.Main

/-!
# The induction after Lemma 2.2

With Lemma 2.2 proved (`lemma_2_2`), Theorem 1.1 and the conjecture follow from the single
statement `Sections4to10Statement` covering Sections 4–10 of the manuscript.
`BLBC.Verified` supplies this argument and gives the unconditional theorems.
-/

namespace BLBC

/-- Theorem 1.1, conditional only on Sections 4–10. -/
theorem mainTheorem_of_sections4to10
    (hcore : ∀ t L Δ : ℕ, 2 ≤ t → 2 ≤ L → Pred t → Sections4to10Statement t L Δ) :
    MainTheorem :=
  mainTheorem_of_remaining (fun t L Δ _ _ _ => lemma_2_2 t L Δ) hcore

/-- The Big-Line–Big-Clique conjecture, conditional only on Sections 4–10. -/
theorem conjecture_of_sections4to10
    (hcore : ∀ t L Δ : ℕ, 2 ≤ t → 2 ≤ L → Pred t → Sections4to10Statement t L Δ) :
    BigLineBigCliqueConjecture :=
  conjecture_of_mainTheorem (mainTheorem_of_sections4to10 hcore)

end BLBC
