import Isomerization

open Lean Elab Command

/- Check the dependencies of every project declaration, including private
   helpers. Reject any axiom outside Lean's usual classical foundation. -/
run_cmd do
  let mut count := 0
  let mut theorems := 0
  let env ← getEnv
  let mut checked : Lean.CollectAxioms.State := {}
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if (privateToUserName name).getRoot == `Isomerization then
      let (_, result) := ((Lean.CollectAxioms.collect name).run env).run checked
      for dep in result.axioms do
        unless permitted.contains dep do
          throwError "{name} depends on unexpected axiom {dep}"
      checked := { result with axioms := #[] }
      count := count + 1
      if let .thmInfo _ := info then
        theorems := theorems + 1
  if theorems = 0 then
    throwError "The audit found no project theorems"
  logInfo m!"Axiom audit passed for {theorems} theorems and {count - theorems} other declarations"
