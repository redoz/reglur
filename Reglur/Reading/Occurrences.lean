import Reglur.Seen

namespace Reglur.Reading
open Lean

structure Occurrences where
  positions : Array (Nat × Nat) := #[]
  requirements : Array String := #[]
deriving ToJson

def responseClause? (rule : Json) : Option Json := do
  let .arr #[clause] := rule.getObjValD "reading"
    | none
  guard (!(clause.getObjValD "outcome").isNull)
  return clause

def exhaustiveProofs (proofs : Array Json) (shown : Array String) : Array String :=
  if shown.isEmpty then
    #[]
  else
    proofs.filterMap fun proof => do
      guard (proof.getObjValD "exhaustive" == .bool true)
      let rules ← (proof.getObjValAs? (Array String) "targets").toOption
      guard (rules.all shown.contains && shown.all rules.contains)
      (proof.getObjValAs? String "id").toOption

/--
Invert written step references once for both editions. Checks on a group
belong to the whole step, never to its individual members.
-/
def stepOccurrences (examples : List Json) (laws : List Law) (catalog : Array Json := #[])
    : Json := Id.run do
  let mut index : Std.TreeMap String Occurrences := {}
  let names := laws.toArray.map (·.source.map Name.toString)
  for story in examples, i in [1:examples.length + 1] do
    let .arr steps := story.getObjValD "steps"
      | continue
    for step in steps, j in [1:steps.size + 1] do
      let .arr sources := step.getObjValD "sources"
        | continue
      for source in sources do
        let .str id := source
          | continue
        let refs := index.getD id {}
        let mut requirements := refs.requirements
        let results :=
          if step.getObjValD "kind" == .str "together" then .null else step.getObjValD "modelChecks"
        if let .arr checks := results then
          for check in checks do
            if check.getObjValD "status" == .str "unreadable" then continue
            let .ok k := check.getObjValAs? Nat "index"
              | continue
            let some (some name) := names[k]?
              | continue
            unless requirements.contains name do
              requirements := requirements.push name
        index := index.insert id ⟨refs.positions.push (i, j), requirements⟩
  let proofs := catalog.filter (·.getObjValD "kind" == .str "proof")
  let readable :=
    catalog.filterMap fun entry => do
      guard (responseClause? entry).isSome
      (entry.getObjValAs? String "id").toOption
  return Json.mkObj (index.toList.map fun (id, refs) =>
    let links := exhaustiveProofs proofs (refs.requirements.filter readable.contains)
    (id, (toJson refs).setObjVal! "exhaustive" (toJson links)))

end Reglur.Reading
