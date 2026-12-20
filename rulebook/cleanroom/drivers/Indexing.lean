import Reglur

namespace Indexing

inductive Scope where
  | self
  | module (crate : String) (super : Bool)
deriving DecidableEq, Repr, Inhabited

structure Entry where
  «class» : Scope
  «type» : String
  event : Nat
deriving DecidableEq, Repr, Inhabited

structure Model where
  latest : Entry := ⟨.self, "", 0⟩
deriving DecidableEq

@[action]
def Model.«match» (m : Model) («class» : Scope) («type» : String) (event : Nat) :
    Reglur.Outcome Model Entry Entry :=
  let item := Entry.mk «class» «type» event
  ⟨item, [item], {m with latest := item}⟩

@[action]
def Model.self (m : Model) (ref : Bool) (params : String) : Reglur.Outcome Model Entry Entry :=
  ⟨m.latest, if ref then [{m.latest with «type» := params}] else [], m⟩

declare_actions

@[observer]
def «async» : Reglur.Observer Model Entry where
  name := "last match"
  sees m := m.latest

declare_rulebook "Indexing"
end Indexing
