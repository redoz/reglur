import Reglur

namespace Freight

inductive Priority where
  | next_day | standard
deriving DecidableEq, Repr, Inhabited

structure Manifest where
  route_id : String
  priority : Priority
  viaStops : List Nat
  customsCode : Option String
deriving DecidableEq, Repr, Inhabited

inductive Ticket where
  | pending
  | ticket (load : Manifest) (signedBy : Option String)
  | sent_back (reasons : List String)
deriving DecidableEq, Repr, Inhabited

structure Model where
  count : Nat := 0
deriving DecidableEq

@[action]
def Model.copyTicket (m : Model) (item : Ticket) : Reglur.Outcome Model Ticket Ticket :=
  ⟨item, [item], ⟨m.count + 1⟩⟩

declare_actions
declare_rulebook "Freight"

def samples : List Ticket :=
  [.pending,
   .ticket ⟨"A", .next_day, [4,3], none⟩ (some "B"),
   .ticket ⟨"B", .standard, [], some "X"⟩ none,
   .sent_back ["late", "damaged"]]
end Freight
