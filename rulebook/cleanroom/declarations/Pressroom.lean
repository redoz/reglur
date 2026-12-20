import Reglur

namespace Pressroom
open Reglur.Scenario

structure Model where
  issued : Nat := 0
deriving DecidableEq

structure Pass where
  serial : Reglur.Handle "pass"
  holder : Reglur.OwnName "journalist"
  note : String
deriving DecidableEq, Repr

@[action]
def Model.issue (m : Model) (holder : Reglur.OwnName "journalist") :
    Reglur.Outcome Model Pass (Reglur.Handle "pass") :=
  let serial : Reglur.Handle "pass" := ⟨m.issued⟩
  ⟨⟨serial, holder, "Ada"⟩, [serial], ⟨m.issued + 1⟩⟩

@[action]
def Model.inspectPass (m : Model) (pass : Pass) :
    Reglur.Outcome Model Pass (Reglur.Handle "pass") :=
  ⟨pass, [], m⟩

declare_actions

@[scenario "Issue and inspect"]
def visit : Scenario Unit := do
  issue ⟨"Ada"⟩
  inspectPass ⟨0, ⟨"Ada"⟩, "Ada"⟩

declare_rulebook "Pressroom"
end Pressroom
