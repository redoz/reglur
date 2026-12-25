import Reglur.Reading
import Reglur.Diagram.Reaction

namespace Reglur.Reading
open Lean Meta

-- Follow the original early-return order, even when a question was reversed.
private partial def responses (node : Json) : List String := Id.run do
  if let .str answer := node.getObjValD "response" then return [answer]
  let .str first := node.getObjValD "exit"
    | return []
  let next := if first == "yes" then "no" else "yes"
  return responses (node.getObjValD first) ++ responses (node.getObjValD next)

/-- Recognise one constructor per item, not an unconditional announcement. -/
private def mappedAnnouncement (value : Expr) : MetaM (Option Json) :=
  lambdaTelescope value fun _ body => do
    let_expr Reglur.Outcome.mk _ _ _ _ notices _ := body.headBeta
      | return none
    let_expr List.map _ _ f items := notices
      | return none
    let .lam _ _ notice _ := f
      | return none
    let some ctor := notice.getAppFn.constName?
      | return none
    let some (.ctorInfo _) := (← getEnv).find? ctor
      | return none
    let some source := items.getAppFn.constName?
      | return none
    let some (.defnInfo _) := (← getEnv).find? source
      | return none
    let announcement := (words ctor).capitalize
    let collection := words source
    return some <| Json.mkObj [
      ("announcement", announcement),
      ("svg", toJson (Diagram.reaction collection announcement)),
      ("source", source.toString), ("collection", collection),
      ("description", (← findDocString? (← getEnv) source).getD "")
    ]

def stepReading (value : Expr) : MetaM Json := do
  let mut data := Json.mkObj []
  if let some graph ← actionOutcomes value then
    data := data.setObjVal! "responses" (toJson (responses graph).eraseDups)
    unless (graph.getObjValD "guard").isNull do
      data := data.setObjVal! "activity" graph
  else if let some choices ← responseChoices value then
    data := data.setObjVal! "responses" (toJson choices.eraseDups)
  if let some reaction ← mappedAnnouncement value then
    data := data.setObjVal! "reaction" reaction
  return data

end Reglur.Reading
