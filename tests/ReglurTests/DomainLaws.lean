import ReglurTests.Lifecycle
import ReglurTests.Support

namespace Orders

open Lean

deriving instance ToJson, FromJson for Status, Order

@[domain]
structure Store where
  orders : List Order
deriving ToJson, FromJson

def inventory : Reglur.Observer Store Store where
  name := "inventory"
  sees := id

def derived : List Reglur.Law := domain_laws% inventory [fulfilment]
def keys : List Reglur.Law := domain_laws% inventory []

#guard derived.map (·.binding)
  == [.domain ``inventory ``Order.number .key, .domain ``inventory ``fulfilment .lifecycle]

def before : Store := ⟨[⟨1, .submitted⟩, ⟨2, .shipped⟩]⟩
def reordered : Store := ⟨[⟨2, .delivered⟩, ⟨1, .approved⟩, ⟨3, .draft⟩]⟩
def skippedApproval : Store := ⟨[⟨1, .shipped⟩]⟩
def wrongStart : Store := ⟨[⟨3, .approved⟩]⟩

example : domain_step% before reordered [fulfilment] := by decide
example : domain_step% before before [fulfilment] := by decide
example : ¬ domain_step% before skippedApproval [fulfilment] := by decide
example : ¬ domain_step% before wrongStart [fulfilment] := by decide

def observations (after : Store) : Reglur.Seen := {
  action := none
  returned := .null
  announced := .null
  before := [("inventory", toJson before)]
  after := [("inventory", toJson after)]
}

def results (laws : List Reglur.Law) (seen : Reglur.Seen) : Except String (List (Option Bool)) :=
  laws.mapM fun law => law.check seen

#guard (results derived (observations reordered)).toOption == some [some true, some true]
#guard (results derived (observations wrongStart)).toOption == some [some true, some false]
#guard (results derived (observations skippedApproval)).toOption == some [some true, some false]
#guard (results keys (observations wrongStart)).toOption == some [some true]
#guard !(results derived { observations before with before := [] }).isOk
#guard !(results derived { observations before with after := [("inventory", .null)] }).isOk

#fails_with "must be a relationship or lifecycle"
  def invalid : List Reglur.Law := domain_laws% inventory [Order]
#end

end Orders
