import Reglur
import ReglurTests.Support

namespace Sales

@[entity number]
structure Order where
  number : Nat
deriving DecidableEq

@[entity id]
structure Line where
  id : Nat
  orderNumber : Nat
deriving DecidableEq

@[domain]
structure Shop where
  orders : List Order
  lines : List Line

@[relationship (per order := .between 1 20) (per line := .exactly 1)]
def contents (order : Order) (line : Line) : Prop :=
  order.number = line.orderNumber

instance (order : Order) (line : Line) : Decidable (contents order line) := by
  unfold contents
  infer_instance

def withLines (n : Nat) : Shop :=
  ⟨[⟨1⟩], (List.range n).map fun i => ⟨i, 1⟩⟩

def emptyShop : Shop := ⟨[], []⟩
example : domain_valid% emptyShop [contents] := by decide
example : ¬domain_valid% (withLines 0) [contents] := by decide
example : domain_valid% (withLines 1) [contents] := by decide
example : domain_valid% (withLines 20) [contents] := by decide
example : ¬domain_valid% (withLines 21) [contents] := by decide

-- A line belonging to another order cannot fill an empty order.
def emptyOrder : Shop := ⟨[⟨1⟩, ⟨2⟩], [⟨10, 1⟩, ⟨11, 1⟩]⟩
example : ¬domain_valid% emptyOrder [contents] := by decide

-- The order has its line, but the second line has no order.
def orphanLine : Shop := ⟨[⟨1⟩], [⟨10, 1⟩, ⟨11, 2⟩]⟩
example : ¬domain_valid% orphanLine [contents] := by decide

@[relationship (per line := .atMost 1) (per order := .atLeast 2)]
def optionalOrder (line : Line) (order : Order) : Prop :=
  line.orderNumber = order.number

instance (line : Line) (order : Order) : Decidable (optionalOrder line order) := by
  unfold optionalOrder
  infer_instance

example : ¬domain_valid% (withLines 1) [optionalOrder] := by decide
example : domain_valid% (withLines 2) [optionalOrder] := by decide
example : domain_valid% (withLines 21) [optionalOrder] := by decide
example : domain_valid% ({ orphanLine with orders := [] }) [optionalOrder] := by decide

-- A line shared by both orders is allowed only if its bound permits it.
@[relationship (per order := .any) (per line := .atMost 1)]
def exclusiveToOrder (order : Order) (line : Line) : Prop :=
  line.orderNumber ≤ order.number

instance (order : Order) (line : Line) : Decidable (exclusiveToOrder order line) := by
  unfold exclusiveToOrder
  infer_instance

@[relationship (per order := .any) (per line := .any)]
def shared (order : Order) (line : Line) : Prop := exclusiveToOrder order line

example : ¬domain_valid% emptyOrder [exclusiveToOrder] := by decide
example : domain_valid% emptyOrder [shared] := by decide

#fails_with "cannot exceed"
  @[relationship (per order := .between 2 1) (per line := .any)]
  def impossible (order : Order) (line : Line) : Prop := contents order line
#end

#fails_with "name both arguments in order"
  @[relationship (per line := .any) (per order := .exactly 1)]
  def swapped (order : Order) (line : Line) : Prop := contents order line
#end

end Sales
