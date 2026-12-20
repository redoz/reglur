import Reglur

namespace Aviary

@[value]
inductive Stage where
  | chick | fledged | released
deriving DecidableEq

@[entity code]
structure Nest where
  code : Nat

@[entity ring]
structure Bird where
  ring : Nat
  nest : Nat
  stage : Stage

@[relationship (per bird := .exactly 1) (per home := .between 0 4)]
def housed (bird : Bird) (home : Nest) : Prop := bird.nest = home.code

@[domain]
structure Census where
  birds : List Bird
  nests : List Nest

@[lifecycle Bird.stage]
def growth : Reglur.Lifecycle Stage where
  initial := .chick
  transitions := [(.chick, .fledged), (.fledged, .released)]
  terminal := [.released]

end Aviary
