import Proof.All

/-! The big-line–big-clique theorem and its strengthened form. -/
namespace BLBC

theorem main_theorem : MainTheorem := AsWritten.mainTheorem_verified

theorem conjecture_verified : BigLineBigCliqueConjecture := AsWritten.blbc_verified

theorem green_70 : Green70Statement := AsWritten.green70_verified

theorem theorem_1_1_on_finite_graphs : Printed.Theorem11 := AsWritten.page_1

theorem finite_threshold : Printed.Corollary12 := AsWritten.finite_N

example : VerificationTargets.Strengthened := mainTheorem_iff_unfolded.mp main_theorem
example : VerificationTargets.Conjecture := conjecture_verified
example : VerificationTargets.Green70 := green_70

end BLBC

open Lean in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless [`BLBC, `Proof, `Manuscript, `Paper, `Submission, `Audit].any (·.isPrefixOf m) do
      continue
    for c in data.constants do
      if c.isUnsafe || c.isAxiom then
        throwError "Unexpected declaration {c.name}"
  for name in [`BLBC.main_theorem, `BLBC.conjecture_verified, `BLBC.green_70,
      `BLBC.theorem_1_1_on_finite_graphs, `BLBC.finite_threshold] do
    let axioms ← collectAxioms name
    for dependency in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains dependency do
        throwError "Unexpected logical dependency {dependency} in {name}"
    logInfo m!"{name} uses only standard axioms."
