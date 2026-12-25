import ReglurSpec.Execution

namespace ReglurSpec

open Lean

/--
Read the declarations in a namespace, including its children. The result
is data, so it can also be used as input to a scenario or a proof.
-/
def inspectDomain (env : Environment) (root : Name) : DomainDefinition := Id.run do
  let mut entities := []
  let mut relationships := []
  let bounds (b : Reglur.Domain.Bounds) : Cardinality := ⟨b.lower, b.upper⟩
  for (name, decl) in Reglur.Domain.registry.getState env do
    unless root.isPrefixOf name do
      continue
    match decl with
    | .entity key =>
      let fields := (getStructureFields env name).toList.map (·.toString)
      entities := { name := name.toString, fields, identity := key.getString! } :: entities
    | .relationship source target left right =>
      relationships :=
        {
          name := name.toString
          source := source.toString
          target := target.toString
          perSource := bounds left
          perTarget := bounds right
        } :: relationships
    | _ => pure ()
  return { entities, relationships }

elab "describe_domain% " root:ident : term => return toExpr (inspectDomain (← getEnv) root.getId)

/-- Read the step declarations before rendering the book or generating a vocabulary. -/
elab "declared_steps% " type:ident : term => do
  let model ← Elab.realizeGlobalConstNoOverloadWithInfo type
  let some declared := (Reglur.Sugar.declaredExt.getState (← getEnv)).find? (·.model == model)
    | throwError "no actions declared for {model}"
  let steps : List Authoring.StepDefinition :=
    declared.steps.toList.map fun step => ⟨
      step.short.toString,
      step.inputs.map Name.toString,
      match step.kind with
      | .fixture => .fixture
      | .event => .event
      | .action => .action
    ⟩
  return toExpr steps

end ReglurSpec
