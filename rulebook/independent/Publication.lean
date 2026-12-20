import Effects

namespace Reglur.Publication
open Lean Elab Command Meta Compiler

open English

def owner (chapters : List Mark) (id : Name) : Option Name :=
  let candidates := chapters.filter fun c => c.decl != id && c.decl.isPrefixOf id
  (candidates.find? fun c => candidates.all (·.decl.isPrefixOf c.decl)).map (·.decl)

def references (entries chapters : List Mark) (subject : Name) : MetaM (List Name) := do
  let mut result : NameSet := {}
  for m in entries do
    unless ["action","fixture","observer","scenario","entity","value","domain","relationship",
        "lifecycle","rule","invariant","transition"].contains m.tag.getString! do continue
    unless owner chapters m.decl == some subject do continue
    let info ← getConstInfo m.decl
    let extra := match info with
      | .inductInfo i => i.ctors
      | _ => []
    for name in m.decl :: extra do
      for ref in (← getConstInfo name).getUsedConstantsAsSet.toList do
        if let some other := owner chapters ref then
          if other != subject then result := result.insert other
  return result.toList.mergeSort Name.lt

elab "chapter_references%" : term => do
  let root ← getCurrNamespace
  let some (all,_) := (assemblies.getState (← getEnv)).find? root | throwError "no book"
  let chapters := (all.filter (·.tag == `chapterMark)).toList
  let data ← chapters.mapM fun c => do
    return (c.decl.toString,(← references all.toList chapters c.decl).map Name.toString)
  return toExpr data

private partial def conclusions (targets : List Name) (e : Expr) : List Name :=
  match e with
  | .forallE _ _ body _ => conclusions targets body
  | .letE _ _ value body _ => conclusions targets (body.instantiate1 value)
  | .mdata _ body => conclusions targets body
  | _ =>
    if e.isAppOf ``And then conclusions targets e.appFn!.appArg! ++ conclusions targets e.appArg!
    else e.getAppFn.constName?.toList.filter targets.contains

private partial def table (env : Environment) (input e : Expr) : Option (List Json) := do
  let row := fun (condition response : String) =>
    Json.mkObj [("condition",condition),("response",response)]
  if e.isAppOf ``ite then
    let_expr ite _ test _ yes no := e | none
    let_expr Eq _ lhs rhs := test | none
    let subject ← projected env input lhs
    let object ← (choice env rhs <|> (projected env input rhs).map ("the " ++ ·))
    return row s!"The {subject} is {object}" (← choice env yes) :: (← table env input no)
  return [row "Otherwise" (← choice env e)]

private def preserved (env : Environment) (before after e : Expr) : Option (List String) := do
  if let .forallE _ _ (.forallE _ test claim _) _ := e then
    let_expr Membership.mem _ _ inst old x := test | none
    let_expr Membership.mem _ _ other new y := claim | none
    guard (inst.isAppOf ``List.instMembership && other.isAppOf ``List.instMembership)
    guard (x == mkBVar 0 && y == mkBVar 1)
    if old == before && new == after then
      return ["Every entry in the original list must also occur in the new list."]
    let key ← projected env before old
    guard (new == mkApp old.appFn! after)
    return [s!"Every entry in the original {key} list must also occur in the new {key} list."]
  let relation ← if e.isAppOf ``Eq then some "stay the same" else do
    let_expr LE.le _ inst _ _ := e | none
    guard (inst.isConstOf ``instLENat)
    pure "not increase"
  let lhs := e.appFn!.appArg!
  let rhs := e.appArg!
  let field ← projected env after lhs
  guard (rhs == mkApp lhs.appFn! before)
  return [s!"The {field} must {relation}."]

private def reading (kind : String) (e : Expr) : MetaM Json :=
  lambdaTelescope e fun args body => do
    if let #[a] := args then
      if let some result := English.state (← getEnv) a body then return toJson [result]
    let #[a,b] := args | return .null
    let clause := fun (lines : List String) (rows : List Json) =>
      toJson [Json.mkObj [("when",""),("requirements",toJson lines),("decisions",toJson rows)]]
    if kind == "transition" then
      if let some lines := preserved (← getEnv) a b body then return clause lines []
      if let some (_,old,p) := each body then
        if let some (new,fields) := existsIn p then
          if old == a && new == b then
            if let some labels := sameFields (← getEnv) fields then
              return toJson [English.clause "For each original entry"
                [s!"The new list must contain an entry with the same {enumerate labels}."]]
    if kind == "rule" then
      if let some result ← English.effects a b body then return result
      if let some result := English.response (← getEnv) a b body then return toJson [result]
      let_expr Eq _ result expression := body | return .null
      unless result == b && expression.isAppOf ``ite do return .null
      if let some rows := table (← getEnv) a expression then
        return clause ["The response must match the first condition that applies."] rows
    return .null

private partial def positions (root : Name) (info : PrettyPrinter.InfoPerPos)
    (text : Widget.TaggedText (Nat × Nat)) (pos : Nat := 0) : Nat × Array (Nat × String) :=
  match text with
  | .text s => (pos + s.utf16Length, #[])
  | .append children => children.foldl (fun (i,refs) c =>
      let (j,more) := positions root info c i
      (j,refs ++ more)) (pos,#[])
  | .tag (k,_) child => Id.run do
      let (endPos,refs) := positions root info child pos
      if let some (.ofTermInfo term) := info.get? k then
        if let some name := term.expr.getAppFn.constName? then
          if root.isPrefixOf name then return (endPos,refs.push (endPos,name.toString))
      return (endPos,refs)

private def statement (root : Name) (expr : Expr) : MetaM (List (String × Json)) := do
  let pretty ← PrettyPrinter.ppExprWithInfos expr
  let text := Widget.TaggedText.prettyTagged pretty.fmt (w := 88)
  let refs := (positions root pretty.infos text).2
  return [("statement",text.stripTags),("refs",toJson refs)]

def catalog (root : Name) (all : Array Mark) (laws : List Name) : MetaM Json := do
  let env ← getEnv
  let entries := all.toList.filter fun m =>
    root.isPrefixOf m.decl || [``action,``scenario,``illustrates].contains m.tag
  let chapters := (entries.filter (·.tag == `chapterMark)).mergeSort fun a b => Name.lt a.decl b.decl
  let chapterData := chapters.map fun c => Json.mkObj [("title",c.title),("id",c.decl.toString),
    ("description",c.note),("parent",toJson ((owner chapters c.decl).map Name.toString))]
  let kinds := fun (s : String) => entries.filter (·.tag.getString! == s)
  let sort := fun (xs : List Mark) => xs.mergeSort fun x y => Name.quickLt x.decl y.decl
  let requirements := sort (kinds "rule") ++ sort (kinds "transition" ++ kinds "invariant")
  let ops ← operations all
  let mut items := #[]
  let domain := entries.filter fun m =>
    ["entity","value","relationship","domain","lifecycle"].contains m.tag.getString!
  for m in sort domain ++ kinds "action" ++ requirements ++ kinds "evidence" ++ kinds "scenario" do
    let id := m.decl
    let kind := if m.tag.getString! == "evidence" then "proof" else m.tag.getString!
    let note := (← findDocString? env id).getD ""
    let mut fields : List (String × Json) := [("id",id.toString),("kind",kind),
      ("name",id.getString!),("description",note.trimAscii.toString),
      ("chapter",toJson ((owner chapters id).map Name.toString))]
    if domain.any (·.decl == id) then
      let extra ← domainFields entries m
      if kind == "value" || kind == "domain" then continue
      if let .obj obj := extra then fields := fields ++ obj.toList
    if kind == "entity" then
      let (params,_) ← signature (id ++ `mk)
      let columns ← params.mapM fun (key,t) => do
        return Json.mkObj [("name",key),("type",(← ppExpr t).pretty)]
      let label := if m.note == "number" then words id.getString! ++ " number" else words m.note
      fields := fields ++ [("fields",toJson columns),("key",m.note),("keyLabel",label)]
    else if kind == "relationship" || kind == "lifecycle" then pure ()
    else if kind == "action" then
      let short := if isStructure env id then id.getString!.decapitalize else id.getString!
      let some op := ops.find? (·.name == short) | throwError "missing action"
      fields := fields ++ [("title",toJson short),("template",toJson (if m.title.isEmpty then none else some m.title)),
        ("inputs",toJson (op.input.map Prod.fst))]
    else
      fields := fields ++ [("title",toJson m.title)]
      if kind == "scenario" then
        let links := (kinds "illustrates").filter (·.decl == id) |>.flatMap (·.targets)
        fields := fields ++ [("targets",toJson (links.map Name.toString))]
      else if kind == "proof" then
        let type := (← getConstInfo id).type
        let links := (conclusions (requirements.map (·.decl)) type).eraseDups
        if links.isEmpty then throwError "theorem concludes no requirement"
        fields := fields ++ [("targets",toJson (links.map Name.toString))] ++ (← statement root type)
      else
        let .defnInfo d ← getConstInfo id | throwError "expected definition"
        fields := fields ++ [("reading",← reading kind d.value)] ++ (← statement root d.value)
    items := items.push (Json.mkObj fields)
  let mut pending := #[]
  let mut seen : NameSet := {}
  for item in items do
    if ![Json.str "relationship",.str "lifecycle"].contains (item.getObjValD "kind") then
      seen := seen.insert (item.getObjValD "id").getStr?.toOption.get!.toName
    for (_,name) in (item.getObjValAs? (List (Nat × String)) "refs").toOption.getD [] do
      pending := pending.push name.toName
  let mut helpers := #[]
  while let some id := pending.back? do
    pending := pending.pop
    if seen.contains id then continue
    seen := seen.insert id
    if id.isImplementationDetail || (env.getProjectionFnInfo? id).isSome ||
        (← getMatcherInfo? id).isSome then continue
    let some (.defnInfo d) := env.find? id | continue
    let item := Json.mkObj ([("id",toJson id.toString),("kind",Json.str "definition")] ++
      (← statement root d.value))
    helpers := helpers.push item
    for (_,name) in (item.getObjValAs? (List (Nat × String)) "refs").toOption.getD [] do
      pending := pending.push name.toName
  let (declarations,scenarios) := items.partition (·.getObjValD "kind" != .str "scenario")
  return Json.mkObj [("chapters",toJson chapterData),("catalog",.arr (declarations ++ helpers ++ scenarios)),
    ("checkSources",toJson (laws.map Name.toString))]

elab "publish_edition" : command => do
  let root ← getCurrNamespace
  let some (all,laws) := (assemblies.getState (← getEnv)).find? root | throwError "no book"
  let data ← liftTermElabM (catalog root all laws)
  emit s!"def publication : Lean.Json := (Lean.Json.parse {reprStr data.compress}).toOption.get!"

end Reglur.Publication

namespace Reglur.Book
open Lean

private def caption (templates : List Json) (action : Json) : String × Option Json := Id.run do
  if let .str name := action then
    let some entry := templates.find? (fun x => x.getObjValD "kind" == .str "action" &&
        x.getObjValD "title" == .str name) | return (action.compress,none)
    return ((entry.getObjValAs? String "template").toOption.getD action.compress,none)
  let .ok obj := action.getObj? | return (action.compress,none)
  let [(name,inputs)] := obj.toList | return (action.compress,none)
  let some entry := templates.find? (fun x => x.getObjValD "kind" == .str "action" &&
      x.getObjValD "title" == .str name) | return (action.compress,none)
  let .ok pattern := entry.getObjValAs? String "template" | return (action.compress,none)
  let mut text := pattern
  let mut extra := false
  for (key,value) in (inputs.getObj?.toOption.get!).toList do
    let token := "{" ++ key ++ "}"
    if pattern.contains token then
      text := text.replace token (value.getStr?.toOption.getD value.compress)
    else extra := true
  return (text,if extra then some inputs else none)

def edition [DecidableEq A] [ToJson A] [ToJson R] (book : Book M A R N)
    (publication : Json) : Except String Json := do
  let items ← publication.getObjValAs? (List Json) "catalog"
  let mut data ← publication.getObj?
  data := data.insert "name" (book.vocabulary.getObjValD "rulebook")
  data := data.insert "checks" (toJson (book.laws.map (·.title)))
  if publication.getObjValD "checkSources" == .arr #[] then
    data := data.insert "checkSources" (toJson (book.laws.map fun _ => Json.null))
  let mut examples := #[]
  for (title,scenario) in book.scenarios do
    let mut model := book.start
    let mut predictable := true
    let mut rows := #[]
    for step in ← book.record scenario do
      let captions := step.actions.map fun a => caption items (toJson a)
      let setup := step.actions.any book.isFixture
      let text := match captions with
        | [(s,_)] => (if setup then "setup: " else "") ++ s
        | _ => "together: " ++ String.intercalate " | " (captions.map Prod.fst)
      let mut row := Json.mkObj [("text",text),("setup",toJson setup)]
      if let [(_,some inputs)] := captions then row := row.setObjVal! "inputs" inputs
      if let [a] := step.actions then
        if predictable then
          let out := book.perform model a
          row := row.setObjVal! "response" (toJson out.returned)
          unless setup do
            let views := book.observers.filterMap fun v =>
              if v.slow && !step.thorough then none else
                some (Json.mkObj [("name",v.name),("before",v.observe model),("after",v.observe out.model)])
            row := row.setObjVal! "views" (toJson views)
          model := out.model
      else predictable := false
      rows := rows.push row
    examples := examples.push (Json.mkObj [("title",title),("steps",.arr rows)])
  return .obj (data.insert "examples" (.arr examples))

end Reglur.Book
