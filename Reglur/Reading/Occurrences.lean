import Reglur.Seen

namespace Reglur.Reading
open Lean

structure Occurrences where
  positions : Array (Nat × Nat) := #[]
  requirements : Array String := #[]
deriving ToJson

/-- Invert written step references once for both editions. A group has no
    predicted check results to attribute to its individual members. -/
def stepOccurrences (examples : List Json) (laws : List Law) : Json := Id.run do
  let mut index : Std.TreeMap String Occurrences := {}
  let names := laws.toArray.map (·.source.map Name.toString)
  for story in examples, i in [1:examples.length+1] do
    let .arr steps := story.getObjValD "steps" | continue
    for step in steps, j in [1:steps.size+1] do
      let .arr sources := step.getObjValD "sources" | continue
      for source in sources do
        let .str id := source | continue
        let refs := index.getD id {}
        let mut requirements := refs.requirements
        if let .arr checks := step.getObjValD "modelChecks" then
          for check in checks do
            if check.getObjValD "status" == .str "unreadable" then continue
            let .ok k := check.getObjValAs? Nat "index" | continue
            let some (some name) := names[k]? | continue
            unless requirements.contains name do requirements := requirements.push name
        index := index.insert id ⟨refs.positions.push (i,j), requirements⟩
  return Json.mkObj (index.toList.map fun (id, refs) => (id, toJson refs))

end Reglur.Reading
