import Reglur

namespace Harbor

namespace Registry
chapter "Registry" where
  description := "Boats and their assigned berths."

@[value]
inductive Position where
  | berthed | sailing
deriving DecidableEq, Lean.FromJson

@[entity number]
structure Berth where
  number : Nat
deriving DecidableEq, Lean.FromJson

@[entity name]
structure Boat where
  name : String
  berth : Nat
  position : Position
deriving DecidableEq, Lean.FromJson

@[relationship (per boat := .exactly 1) (per berth := .atMost 1)]
def assigned (boat : Boat) (berth : Berth) : Prop := boat.berth = berth.number

instance (a : Boat) (b : Berth) : Decidable (assigned a b) := by
  unfold assigned
  infer_instance

@[domain]
structure Register where
  berths : List Berth
  boats : List Boat
deriving DecidableEq, Lean.FromJson
end Registry

structure Model where
  register : Registry.Register := ⟨[⟨1⟩],[⟨"Iris",1,.berthed⟩]⟩
deriving DecidableEq

@[observer]
def manifest : Reglur.Observer Model Registry.Register where
  name := "harbor register"
  sees := Model.register

end Harbor
