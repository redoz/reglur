import Fixtures.Harbor.Actions

namespace Harbor.Voyages
open Reglur.Scenario

@[scenario "A return keeps the berth", illustrates [Registry.allocated]]
def roundTrip : Scenario Unit := do
  depart "Iris"
  let ok ← Harbor.arrive "Iris"
  expect ok = true
  let r ← see manifest
  expect r.boats = [⟨"Iris",1,.berthed⟩]

end Harbor.Voyages
