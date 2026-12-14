import Manuscript.LocalLimit
import Manuscript.Integrability
import Manuscript.Stationary
import Manuscript.Blocked
import Manuscript.Linear
import Manuscript.Jacobian
import Submission.PageOne
import Submission.Field
import Submission.Atoms
import Manuscript.Exclusion
import Manuscript.Rotation
import Manuscript.Exhaustion
import Manuscript.Reduction
import Manuscript.CompactColumns
import Manuscript.Resampling
import Manuscript.Tightness
import Manuscript.Adjacent
import Manuscript.Lower

/-! Proof reuse for the submitted argument. The old library is read-only.
For each changed proof, give the kernel a new theorem with the identical
type and the updated term. Only theorem references are changed. Every
new declaration is checked and exported in the ordinary way. -/
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
open Lean in
run_cmd do
  let env ← getEnv
  let mut localNames : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless [`BLBC,`Submission,`Manuscript].any (·.isPrefixOf m) do continue
    for c in data.constants do
      if c.isUnsafe || c.isAxiom then throwError "Unexpected declaration {c.name}"
      localNames := localNames.insert c.name
  let updates : List (Name × Name) := [
    (`BLBC.Submission.lemma_3_2,`BLBC.Manuscript.Reduction.lemma_3_2),
    (`BLBC.Sweep.Fields.strip_bound,`BLBC.Sweep.Fields.Manuscript.strip_bound),
    (`BLBC.Sweep.Fields.global_field,`BLBC.Sweep.Fields.Manuscript.global_field),
    (`BLBC.Sweep.Local.local_limit,`BLBC.Sweep.Local.Manuscript.local_limit),
    (`BLBC.Sweep.Local.no_loss,`BLBC.Sweep.Local.Manuscript.no_loss),
    (`BLBC.Sweep.Local.component_columns,`BLBC.Sweep.Local.Manuscript.component_columns),
    (`BLBC.Sweep.Local.linear_limits,`BLBC.Sweep.Local.Manuscript.linear_limits),
    (`BLBC.Sweep.Jacobian.weak,`BLBC.Sweep.Jacobian.Manuscript.weak),
    (`BLBC.Sweep.no_first_atom,`BLBC.Sweep.Manuscript.Atoms.no_first_atom),
    (`BLBC.anchor,`BLBC.Manuscript.anchor),
    (`BLBC.submitted_bounded_of_rigid_windows,`BLBC.Manuscript.bounded_of_rigid_windows),
    (`BLBC.Sweep.lemma_4_1,`BLBC.Sweep.Manuscript.First.lemma_5_2),
    (`BLBC.ThreeCol.three_columns,`BLBC.Manuscript.Columns.three_columns),
    (`BLBC.Sweep.choose_columns,`BLBC.Sweep.Manuscript.choose_columns),
    (`BLBC.Sweep.submitted_normalized_sequence,`BLBC.Sweep.Manuscript.normalized_sequence),
    (`BLBC.Sweep.tail_count,`BLBC.Sweep.Manuscript.tail_count),
    (`BLBC.Sweep.Layers.lift_of_segments,`BLBC.Sweep.Layers.Manuscript.lift_of_segments)]
  let mut replace : NameMap Name := {}
  for (a,b) in updates do
    let some (.thmInfo u) := env.find? a | throwError "No theorem {a}"
    let some (.thmInfo v) := env.find? b | throwError "No theorem {b}"
    unless ← Elab.Command.liftTermElabM (Meta.isDefEq u.type v.type) do
      throwError "Mismatched propositions at {a} and {b}"
    replace := replace.insert a b
  let roots := [`BLBC.Submission.page_one,`BLBC.Submission.theorem_1_1,
    `BLBC.Submission.corollary_1_2,`BLBC.Submission.green70,
    `BLBC.Submission.proposition_14_3,`BLBC.Submission.lemma_14_2,`BLBC.Submission.lemma_6_2]
  let mut todo := roots.toArray.map fun n => (n,false)
  let mut sorted := #[]
  let mut seen : NameSet := {}
  while let some (a,done) := todo.back? do
    todo := todo.pop
    if done then
      sorted := sorted.push a
      continue
    if seen.contains a then continue
    seen := seen.insert a
    let n := (replace.find? a).getD a
    let some c := env.find? n | throwError "Missing {n}"
    todo := todo.push (a,true)
    for d in c.getUsedConstantsAsSet do
      if localNames.contains d then todo := todo.push (d,false)
  let mut count : Nat := 0
  for a in sorted do
    let n := (replace.find? a).getD a
    let some c := env.find? n | throwError "Missing {n}"
    let .thmInfo t := c | continue
    let value := t.value.replace fun e => do
      let .const b us := e | none
      let b' ← replace.find? b
      return mkConst b' us
    if value == t.value then continue
    let dest := `Matched ++ n
    let info := { t with name := dest, value := value, all := [dest] }
    Elab.Command.liftCoreM <| addDecl (.thmDecl info)
    replace := replace.insert a dest
    count := count + 1
  logInfo m!"Kernel submitted {count} changed proof terms"
  for (n,b) in updates do
    if !seen.contains n then throwError "Unreached replacement at {n}"
    logInfo m!"{n} now uses {b}"

namespace BLBC.Manuscript
theorem mainTheorem_verified : MainTheorem := Matched.BLBC.Submission.theorem_1_1
theorem blbc_verified : BigLineBigCliqueConjecture := Matched.BLBC.Submission.corollary_1_2
theorem green70_verified : Green70Statement := Matched.BLBC.Submission.green70
theorem page_one : Submission.PageOne := Matched.BLBC.Submission.page_one
end BLBC.Manuscript
