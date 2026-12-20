import Fixtures.Harbor.Actions

namespace Harbor.Voyages.Outbound
open Reglur.Scenario

@[scenario "One departure per voyage", illustrates [Policy.startsAlongside]]
def once : Scenario Unit := do
  let first ← depart "Iris"
  expect first = true
  let again ← depart "Iris"
  expect again = false

end Harbor.Voyages.Outbound
