import Fixtures.Harbor.Registry

namespace Harbor.Voyages.Outbound
open Harbor.Registry
chapter "Departure"

@[lifecycle Boat.position]
def journey : Reglur.Lifecycle Position where
  initial := .berthed
  terminal := []
  transitions := [(.berthed,.sailing),(.sailing,.berthed)]

@[action "depart on {boat}"]
structure Depart where
  boat : String

namespace Policy
@[transition "A new boat starts at a berth"]
def startsAlongside (before after : Register) : Prop :=
  domain_step% before after [journey]
end Policy

end Harbor.Voyages.Outbound
