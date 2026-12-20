import Reglur

namespace Canopy

def gauge : Reglur.Observer Nat Nat where
  name := "rainfall"
  sees := id

namespace Forest

@[rule "Collect all the rain"]
def yieldOf (rain collected : Nat) : Prop := collected = rain

@[invariant "Collect at most ten"]
def capacity (collected : Nat) : Prop := collected ≤ 10

end Forest

namespace Orchard

@[rule "Collect half the rain"]
def yieldOf (rain collected : Nat) : Prop := collected = rain / 2

@[invariant "Collect at most five"]
def capacity (collected : Nat) : Prop := collected ≤ 5

end Orchard

open Forest Orchard

def harvest := rules_for% [Forest.yieldOf, Orchard.yieldOf]
def limits := laws_for% gauge [Orchard.capacity, Forest.capacity]

end Canopy
