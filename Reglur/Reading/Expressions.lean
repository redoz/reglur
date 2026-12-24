import Reglur.Domain
import Reglur.Rules
import Reglur.Outcome
import Reglur.Reading.Model

/-! Patterns shared by the readers. Match declarations and bound variables in Lean expressions. -/

namespace Reglur.Reading

open Lean Meta

/-- Use the same key terminology in requirements, entity diagrams and action inputs. -/
def fieldLabel (env : Environment) (field : Name) : String := Id.run do
  let label := words field
  let some (.entity key) := Domain.lookup env field.getPrefix | return label
  if field != key then return label
  match label with
  | "number" => return words field.getPrefix ++ " number"
  | "id" => return words field.getPrefix ++ " ID"
  | _ => return label

namespace Recognize

def fieldOf (env : Environment) (base e : Expr) : Option Name := do
  let .app (.const field _) obj := e | none
  guard (obj == base && (env.getProjectionFnInfo? field).isSome)
  return field

def enumName (env : Environment) (e : Expr) : Option Name := do
  let .const name _ := e | none
  let some (.ctorInfo _) := env.find? name | none
  return name

def enumValue (env : Environment) (e : Expr) : Option String := do
  return "“" ++ (words (← enumName env e)).capitalize ++ "”"

private def isLiteral (env : Environment) (value : Expr) : Bool :=
  value.isAppOf ``OfNat.ofNat || value.isAppOf ``List.nil ||
    value.isLit || (enumName env value).isSome

def fieldFirst (env : Environment) (left right : Expr) : Expr × Expr :=
  if isLiteral env left && !isLiteral env right then (right, left) else (left, right)

def equality (env : Environment) (test : Expr) : Option (Expr × Expr) := do
  let_expr Eq _ left right := test | none
  return fieldFirst env left right

def collection (env : Environment) (base e : Expr) : Option Domain.Collection := do
  let field ← fieldOf env base e
  let .domain fields ← Domain.lookup env field.getPrefix | none
  fields.find? (·.field == field)

def beforeOf (env : Environment) (request e : Expr) : Option Name := do
  let field ← fieldOf env request e
  guard (field.getString! == "before")
  let .forallE _ _ (.const type _) _ := (← env.find? field).type | none
  return type

def memberOf (test item : Expr) : Option Expr := do
  let_expr Membership.mem _ _ inst rows x := test | none
  guard (x == item && inst.isAppOf ``List.instMembership)
  return rows

def implication (e : Expr) : Option (Expr × Expr) := do
  let .forallE _ premise body _ := e | none
  guard (!body.hasLooseBVar 0)
  return (premise, body.lowerLooseBVars 1 1)

def enumerate (labels : List String) : String :=
  match labels.reverse with
  | [] => ""
  | [only] => only
  | last :: rest => String.intercalate ", " rest.reverse ++ " and " ++ last

def mappedField (env : Environment) (e : Expr) : Option (Name × Expr) := do
  let_expr List.map _ _ projection rows := e | none
  let .lam _ _ body _ := projection | none
  return (← fieldOf env (mkBVar 0) body, rows)

def uniqueField (env : Environment) (body : Expr) : Option (Name × Expr) := do
  let_expr List.Nodup _ values := body | none
  mappedField env values

-- Follow only Lean's actual parent projections, including indirect parents.
partial def requestProjection (env : Environment) (request e : Expr) : Option Name := do
  let .app _ obj := e | none
  if obj != request then
    let parent ← requestProjection env request obj
    let _ ← isSubobjectField? env parent.getPrefix (.mkSimple parent.getString!)
  fieldOf env obj e

def requestField (env : Environment) (request e : Expr) : Option String :=
  (requestProjection env request e).map words

abbrev ReadM := OptionT MetaM

def requireSome (value : Option α) : ReadM α :=
  OptionT.mk (pure value)

def enumeration (value : Expr) : ReadM InductiveVal := do
  let env ← getEnv
  let some name := (← inferType value).constName? | failure
  let some (.inductInfo type) := env.find? name | failure
  guard (type.numParams == 0 && type.numIndices == 0 && type.levelParams.isEmpty)
  for constructor in type.ctors do
    let some (.ctorInfo info) := env.find? constructor | failure
    guard (info.numFields == 0)
  return type

-- Match alternatives need not be written in constructor order.
def specialise (matcher : MatcherApp) (args : Array Expr) : ReadM Expr := do
  guard (args.size == matcher.discrs.size)
  let .reduced value ← reduceMatcher? {matcher with discrs := args}.toExpr | failure
  return value

end Recognize

end Reglur.Reading
