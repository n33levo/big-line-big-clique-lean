import BLBC.Conditional
import BLBC.Section10.Main

/-!
# Theorem 1.1, the Big-Line–Big-Clique conjecture and Green's Problem 70

The analytic argument starts with unbounded admissibility. It performs the
finite-field reduction when constructing the first sweep. A fortiori it
excludes an unbounded family already known to be nonrigid.
-/
namespace BLBC

theorem sections4to10_verified (t L Δ : ℕ) (hp : Pred t) : Sections4to10Statement t L Δ := by
  intro hn
  apply Sweep.Fields.motion_contradiction (L := L) (Δ := Δ) hp
  intro N
  obtain ⟨P,Del,ha,_,hcard⟩ := hn N
  exact ⟨P,Del,ha,hcard⟩

/-- The strengthened statement with arbitrary bounded-degree deletions. -/
theorem mainTheorem_verified : MainTheorem :=
  mainTheorem_of_sections4to10 (fun t L Δ _ _ => sections4to10_verified t L Δ)

/-- The same result with the project-specific definitions expanded. -/
theorem mainTheoremUnfolded_verified : MainTheoremUnfolded :=
  mainTheorem_iff_unfolded.mp mainTheorem_verified

/-- The unrestricted conjecture, with visibility relative to the full point set. -/
theorem blbc_verified : BigLineBigCliqueConjecture :=
  conjecture_of_mainTheorem mainTheorem_verified

theorem big_line_big_clique : BigLineBigCliqueConjecture := blbc_verified

/-- The independent formulation including the cases of sizes zero and one. -/
theorem green70_verified : Green70Statement :=
  conjecture_iff_green70.mp blbc_verified

end BLBC

