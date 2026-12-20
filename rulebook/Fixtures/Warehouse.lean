import Reglur

namespace Warehouse
open Reglur.Scenario

inductive Status where
  | openBin | sealed | removed
deriving DecidableEq, Repr

inductive Response where
  | moved | missing | sameBin | empty | unavailable | tooFew | sealed | opened | removed | occupied
deriving DecidableEq, Repr

@[entity number]
structure Bin where
  number : Nat
  zone : String
  units : Nat
  status : Status
deriving DecidableEq

@[entity number]
structure Shipment where
  number : Nat
  source : Nat
  destination : Nat
  amount : Nat
  reference : Nat
deriving DecidableEq

@[entity reference]
structure Order where
  reference : Nat
  source : Nat
  destination : Nat
  amount : Nat
  response : Response
deriving DecidableEq

@[relationship (per shipment := .exactly 1) (per order := .atMost 1)]
def fulfils (shipment : Shipment) (order : Order) : Prop :=
  shipment.reference = order.reference

@[domain]
structure Inventory where
  bins : List Bin
  shipments : List Shipment
  orders : List Order
deriving DecidableEq

def Inventory.bin (book : Inventory) (number : Nat) :=
  book.bins.find? fun b => b.number == number

@[invariant "Every successful order has a matching shipment"]
def matching (book : Inventory) : Prop :=
  ∀ o ∈ book.orders,
    (o.response = .moved ↔ ∃ s ∈ book.shipments, fulfils s o) ∧
    ∀ s ∈ book.shipments, fulfils s o →
      s.source = o.source ∧ s.destination = o.destination ∧ s.amount = o.amount

namespace Movement
chapter "Moving stock"

structure Request where
  before : Inventory
  source : Nat
  destination : Nat
  amount : Nat
  reference : Nat

def Request.refusal (r : Request) : Option Response :=
  match r.before.bin r.source, r.before.bin r.destination with
  | some a, some b =>
    if r.source = r.destination then some .sameBin
    else if r.amount = 0 then some .empty
    else if a.status = .sealed ∨ b.status = .sealed then some .unavailable
    else if a.units < r.amount then some .tooFew
    else none
  | _, _ => some .missing

@[rule "Decide whether to move stock"]
def decision (r : Request) (e : Reglur.Effect Inventory Response) : Prop :=
  e.returned = r.refusal.getD .moved

@[rule "A refusal leaves the bins and shipments unchanged"]
def harmless (r : Request) (e : Reglur.Effect Inventory Response) : Prop :=
  e.returned ≠ .moved → e.after.bins = r.before.bins ∧ e.after.shipments = r.before.shipments

@[rule "Only a completed move may change the inventory"]
def refused (r : Request) (e : Reglur.Effect Inventory Response) : Prop :=
  e.returned ≠ .moved → e.after = r.before

@[rule "Keep bin order and location"]
def stable (r : Request) (e : Reglur.Effect Inventory Response) : Prop :=
  e.after.bins.map (fun b => (b.number,b.zone,b.status)) =
    r.before.bins.map (fun b => (b.number,b.zone,b.status))

@[rule "Move the requested units"]
def units (r : Request) (e : Reglur.Effect Inventory Response) : Prop :=
  e.returned = .moved →
  ∀ a ∈ r.before.bins, ∃ b ∈ e.after.bins, a.number = b.number ∧
    if a.number = r.source then b.units + r.amount = a.units
    else if a.number = r.destination then b.units = a.units + r.amount
    else b.units = a.units

@[rule "Record the shipment"]
def append (r : Request) (e : Reglur.Effect Inventory Response) : Prop :=
  e.returned = .moved →
    e.after.shipments = r.before.shipments ++
      [⟨r.before.shipments.length + 1,r.source,r.destination,r.amount,r.reference⟩]
end Movement

namespace Access
chapter "Bin access"

structure Request where
  before : Inventory
  number : Nat
  target : Status

def Request.response (r : Request) : Response :=
  match r.before.bin r.number with
  | none => .missing
  | some b =>
    match b.status,r.target with
    | .removed,_ => .removed
    | .sealed,.openBin => .opened
    | .sealed,_ => .unavailable
    | .openBin,.sealed => .sealed
    | .openBin,.openBin => .opened
    | .openBin,.removed => if b.units = 0 then .removed else .occupied

@[rule "Remove an empty bin"]
def removal (r : Request) (e : Reglur.Effect Inventory Response) : Prop :=
  r.target = .removed → e.returned = r.response

@[rule "Seal or open a bin"]
def access (r : Request) (e : Reglur.Effect Inventory Response) : Prop :=
  r.target ≠ .removed → e.returned = r.response

def Request.accepted (r : Request) : Bool := r.response == .sealed || r.response == .opened

def Request.result (r : Request) : Inventory :=
  if r.accepted then
    { r.before with bins := r.before.bins.map fun b =>
        if b.number = r.number then { b with status := r.target } else b }
  else r.before

@[rule "Only change the selected status"]
def statusOnly (r : Request) (e : Reglur.Effect Inventory Response) : Prop :=
  e.after = r.result
end Access

structure Model where
  inventory : Inventory := ⟨[],[],[]⟩
deriving DecidableEq

@[action "remove bin {number}"]
def Model.remove (m : Model) (number : Nat) : Reglur.Outcome Model Response String :=
  let r : Access.Request := ⟨m.inventory,number,.removed⟩
  ⟨r.response, [], m⟩

declare_actions

@[scenario "Unknown bin", illustrates [Access.removal]]
def absent : Scenario Unit := do
  let result ← remove 8
  expect result = Response.missing

declare_rulebook "Warehouse"
end Warehouse
