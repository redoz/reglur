import Reglur
import ReglurTests.Support

namespace ReglurTests.Vocabulary

structure Model where
deriving DecidableEq

structure Series (F : Type → Type) (α : Type) where
  readings : F α

structure Tagged (κ α : Type) where
  key : κ
  value : α

inductive Level : Nat → Type where
  | ground {n} : Level n
  | above {n} (next : Level (n + 1)) : Level n

#fails_with "indexed driver type"
  @[action] def Model.read (m : Model) : Reglur.Outcome Model Nat (Level 0) := ⟨0, [], m⟩
  declare_actions
  declare_rulebook "Indexed notice"
#end

#fails_with "expected a named type constructor"
  @[action] def Model.read (m : Model) :
      Reglur.Outcome Model Nat (Series (fun α => List (Option α)) Nat) := ⟨0, [], m⟩
  declare_actions
  declare_rulebook "Anonymous constructor"
#end

#fails_with "adjacent options"
  @[action] def Model.read (m : Model) :
      Reglur.Outcome Model Nat (Series Option (Option Nat)) := ⟨0, [], m⟩
  declare_actions
  declare_rulebook "Ambiguous null after substitution"
#end

structure Destination (α : Type) where
  target : α

inductive Page where
  | redirect (destination : Destination Page)

#fails_with "no finite value for driver types"
  @[action] def Model.read (m : Model) : Reglur.Outcome Model Nat Page := ⟨0, [], m⟩
  declare_actions
  declare_rulebook "Required cycle through a record"
#end

mutual
inductive Route (α : Type) where
  | finish
  | travel (leg : Leg α)
  | pause (rest : Route α)
inductive Leg (α : Type) where
  | via (port : α) (next : Route α)
end

structure Contents (α : Type) where
  children : List α

structure Shortcut (α : Type) where
  target : Option α

inductive Entry where
  | folder (items : Contents Entry)
  | link (destination : Shortcut Entry)

structure Report where
  first : Route String
  second : Route (Option Nat)
  entries : Entry
  sensor : Series (Tagged String) Bool
  samples : Option (List (Option Int))

@[action]
def Model.read (m : Model) : Reglur.Outcome Model Nat Report := ⟨0, [], m⟩

declare_actions
declare_rulebook "Recursive notices"

open Lean (Json toJson)

private def types : Json :=
  ((Json.parse (rulebook.vocabulary.getD "")).toOption.getD .null).getObjValD "types"

#guard (types.getObj?.toOption.map (·.size)) == some 10
#guard (types.getObjValD "SeriesOfTaggedOfStringBool").compress
  == r#"{"record":[{"name":"readings","type":{"ref":"TaggedOfStringBool"}}]}"#
#guard ["String", "OptionOfNat"].all fun label =>
  let leg := types.getObjValD ("LegOf" ++ label)
  let route := types.getObjValD ("RouteOf" ++ label)
  leg.compress.contains ("\"ref\":\"RouteOf" ++ label ++ "\"")
    && route.compress.contains ("\"ref\":\"LegOf" ++ label ++ "\"")

#guard (toJson (Route.travel (.via "Dover" (.pause .finish)))).compress
  == r#"{"travel":{"leg":{"via":{"next":{"pause":{"rest":"finish"}},"port":"Dover"}}}}"#
#guard (toJson (Entry.folder ⟨[.link ⟨none⟩, .link ⟨some (.folder ⟨[]⟩)⟩]⟩)).compress
  == r#"{"folder":{"items":{"children":[{"link":{"destination":{"target":null}}},{"link":{"destination":{"target":{"folder":{"items":{"children":[]}}}}}}]}}}"#
#guard ([none, some [], some [none], some [some 0]] : List (Option (List (Option Int)))).map
    (fun samples =>
      (toJson (Report.mk .finish .finish (.link ⟨none⟩) ⟨⟨"north", true⟩⟩ samples)
        |>.getObjValD "samples").compress)
  == ["null", "[]", "[null]", "[0]"]

end ReglurTests.Vocabulary
