import Manuscript.Endgame
import Manuscript.WindowTails
import Manuscript.Circle
import Manuscript.Orthogonal
import Manuscript.EuclideanLimit

open BLBC

#print BLBC.Manuscript.mainTheorem_verified
#print BLBC.Manuscript.blbc_verified
#print axioms BLBC.Manuscript.mainTheorem_verified
#print axioms BLBC.Manuscript.blbc_verified
#print axioms BLBC.Manuscript.page_one
#print axioms BLBC.Manuscript.green70_verified
#print axioms BLBC.Sweep.Local.Manuscript.real_stationarity
#print axioms BLBC.Sweep.Local.Manuscript.uniform_window_tails
#print axioms BLBC.Sweep.Fields.Manuscript.smoothing_L2
#print axioms BLBC.Sweep.Fields.Manuscript.smooth_span
#print axioms BLBC.Sweep.Fields.Manuscript.orthogonal_convolution
#print axioms BLBC.Manuscript.diameter
#print axioms BLBC.Sweep.Manuscript.Euclidean.lemma_8_1
#print axioms BLBC.Sweep.Manuscript.Euclidean.eq_8_2_for_eta
#print axioms BLBC.Sweep.Manuscript.Euclidean.lemma_8_2
#print axioms BLBC.Sweep.Manuscript.Euclidean.lemma_8_3
#print axioms Printed.theorem_1_1
#print axioms Printed.corollary_1_2
#print axioms Printed.conjecture
#print axioms Printed.strengthened
#print axioms Printed.green70

#print BLBC.Manuscript.theorem_1_1
#print BLBC.Manuscript.corollary_1_2
#print axioms BLBC.Manuscript.proposition_12_1
#print axioms BLBC.Manuscript.lemma_14_1
#print axioms BLBC.Manuscript.final_contradiction
#print axioms BLBC.Manuscript.theorem_1_1
#print axioms BLBC.Manuscript.page_1
#print axioms BLBC.Manuscript.corollary_1_2
#print axioms BLBC.Manuscript.finite_N
#print axioms BLBC.Manuscript.green_70

example : MainTheoremUnfolded := mainTheorem_iff_unfolded.mp BLBC.Manuscript.mainTheorem_verified
example : ∀ ℓ k : ℕ, 2 ≤ ℓ → 2 ≤ k → ∃ N : ℕ, ∀ P : Finset (ℝ × ℝ), N ≤ P.card →
    (∃ S ⊆ P, S.card = ℓ ∧ Collinear ℝ (S : Set (ℝ × ℝ))) ∨
    (∃ S ⊆ P, S.card = k ∧
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ r ∈ P, r ∉ openSegment ℝ p q) := BLBC.Manuscript.blbc_verified

open Lean in
run_cmd do
  let env ← getEnv
  let mut project : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless (`Audit).isPrefixOf m || (`BLBC).isPrefixOf m || (`Submission).isPrefixOf m || (`Manuscript).isPrefixOf m do continue
    for c in data.constants do
      if c.isUnsafe || c.isAxiom then throwError "Invalid declaration {c.name}"
      project := project.insert c.name
  let lastSection := [`BLBC.Manuscript.theorem_1_1, `BLBC.Manuscript.page_1,
    `BLBC.Manuscript.corollary_1_2, `BLBC.Manuscript.finite_N, `BLBC.Manuscript.green_70]
  for root in [`BLBC.Manuscript.page_one, `BLBC.Manuscript.blbc_verified, `BLBC.Manuscript.mainTheorem_verified, `BLBC.Manuscript.green70_verified,
      `Printed.theorem_1_1, `Printed.corollary_1_2, `Printed.conjecture, `Printed.strengthened, `Printed.green70] ++ lastSection do
    let mut todo := #[root]
    let mut seen : NameSet := {}
    while let some n := todo.back? do
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some c := env.find? n | throwError "Missing {n}"
      for d in c.getUsedConstantsAsSet do
        if project.contains d then todo := todo.push d
    for n in [`BLBC.Submission.overlap,
        `BLBC.Submission.difference_matrix,
        `BLBC.Submission.finite_simple_zeros,
        `BLBC.submitted_lemma_3_3,
        `BLBC.Manuscript.Reduction.lemma_3_2,
        `BLBC.Sweep.Fields.Manuscript.strip_bound,
        `BLBC.Sweep.Fields.Manuscript.global_field,
        `BLBC.Sweep.Local.Manuscript.local_limit,
        `BLBC.Sweep.Local.Manuscript.no_loss,
        `BLBC.Sweep.Local.Manuscript.component_columns,
        `BLBC.Sweep.Local.Manuscript.linear_limits,
        `BLBC.Sweep.Jacobian.Manuscript.weak,
        `BLBC.Sweep.Manuscript.Atoms.no_first_atom,
        `BLBC.Manuscript.anchor,
        `BLBC.Manuscript.bounded_of_rigid_windows,
        `BLBC.Sweep.Manuscript.First.lemma_5_2,
        `BLBC.Manuscript.Columns.three_columns,
        `BLBC.Sweep.Manuscript.choose_columns,
        `BLBC.Sweep.Manuscript.normalized_sequence,
        `BLBC.Sweep.Manuscript.tail_count,
        `BLBC.Sweep.Layers.Manuscript.lift_of_segments,
        `BLBC.Submission.finite_normalized,
        `BLBC.Sweep.submitted_first_sweep,
        `BLBC.Sweep.submitted_projective_normalization,
        `BLBC.Sweep.submitted_second_sweep,
        `BLBC.Sweep.Local.lemma_8_3,
        `BLBC.Sweep.Layers.submitted_proposition_9_1,
        `BLBC.Submission.eq_5_5,
        `BLBC.Submission.eq_5_6,
        `BLBC.Manuscript.Reduction.specialize,
        `BLBC.Manuscript.plane_count,
        `BLBC.Manuscript.Columns.cauchy,
        `BLBC.Sweep.Manuscript.double_sample,
        `BLBC.Sweep.Manuscript.lemma_8_1,
        `BLBC.Sweep.Manuscript.eq_8_2,
        `BLBC.Sweep.Local.Manuscript.full_local_limit,
        `BLBC.Sweep.Local.Manuscript.real_stationarity,
        `BLBC.Sweep.Local.Manuscript.discard,
        `BLBC.Sweep.Local.Manuscript.small_tails,
        `BLBC.Manuscript.Coupling.skorokhod,
        `BLBC.Sweep.Local.Manuscript.lemma_11_2,
        `BLBC.Sweep.Local.Manuscript.positive_part,
        `BLBC.Sweep.Local.Manuscript.first_fatou,
        `BLBC.Sweep.Local.Manuscript.second_fatou,
        `BLBC.Sweep.Local.Manuscript.cellDerivative_eq,
        `BLBC.Sweep.Local.Manuscript.affine_of_edges,
        `BLBC.Sweep.Jacobian.Manuscript.gradient_L2,
        `BLBC.Sweep.Jacobian.Manuscript.lipschitz_divergence,
        `BLBC.Sweep.Jacobian.Manuscript.cancellation,
        `BLBC.Sweep.Manuscript.Atoms.witness,
        `BLBC.Sweep.Manuscript.Atoms.window_upper,
        `BLBC.Sweep.Layers.Manuscript.adjacent_survive,
        `BLBC.Sweep.Fields.Manuscript.field_on_inner,
        `BLBC.Sweep.Fields.Manuscript.unique_fields] do
      unless seen.contains n || seen.contains (`Matched ++ n) do throwError "Missing dependency {n} of {root}"
      if root == `BLBC.Manuscript.mainTheorem_verified then
        let actual := if seen.contains n then n else `Matched ++ n
        logInfo m!"Verified dependency {actual}"
    let finish := if lastSection.contains root then
      [`BLBC.Manuscript.proposition_12_1, `BLBC.Manuscript.lemma_14_1,
       `BLBC.Manuscript.measurable_fit, `Matched.BLBC.Submission.proposition_14_3,
       `BLBC.Manuscript.final_contradiction]
      else [`Matched.BLBC.Sweep.Fields.submitted_motion_contradiction]
    for n in finish do
      unless seen.contains n do throwError "Missing final step {n} at {root}"
      if root == `BLBC.Manuscript.theorem_1_1 || root == `BLBC.Manuscript.mainTheorem_verified then
        logInfo m!"Verified final step {n} of {root}"
    for n in [`BLBC.Submission.lemma_3_2,
        `BLBC.Sweep.Fields.strip_bound,
        `BLBC.Sweep.Fields.global_field,
        `BLBC.Sweep.Local.local_limit,
        `BLBC.Sweep.Local.no_loss,
        `BLBC.Sweep.Local.component_columns,
        `BLBC.Sweep.Local.linear_limits,
        `BLBC.Sweep.Jacobian.weak,
        `BLBC.Sweep.no_first_atom,
        `BLBC.anchor,
        `BLBC.submitted_bounded_of_rigid_windows,
        `BLBC.Sweep.lemma_4_1,
        `BLBC.ThreeCol.three_columns,
        `BLBC.Sweep.choose_columns,
        `BLBC.Sweep.submitted_normalized_sequence,
        `BLBC.Sweep.tail_count,
        `BLBC.Sweep.Layers.lift_of_segments,
        `BLBC.Sweep.Jacobian.pairing_limit,
        `BLBC.Sweep.Jacobian.pairing_bound,
        `BLBC.Sweep.plucker_upper,
        `BLBC.Sweep.Local.realize,
        `BLBC.Sweep.Local.drift_limit,
        `BLBC.Sweep.Local.weak_deficit,
        `BLBC.Sweep.Local.no_deletions,
        `BLBC.Sweep.Local.support_realization,
        `BLBC.card_inter_cross, `BLBC.Alg.finite_nonsingular_solutions, `BLBC.finite_normalized,
        `BLBC.lemma_2_2, `BLBC.remaining_of_mainTheorem, `BLBC.mainTheorem_verified,
        `BLBC.Submission.converse] do
      if seen.contains n then throwError "Unexpected dependency {n} of {root}"
    logInfo m!"{root} passed all required and excluded dependency checks."
