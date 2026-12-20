import Fixtures.Harbor.Weather

namespace Weather
open Reglur.Scenario

namespace Forecast
@[transition "Report numbers cannot go backwards"]
def current (before after : Reading) : Prop := before.total ≤ after.total

@[scenario "Read two forecasts", illustrates [current]]
def forecast : Scenario Unit := do
  let first ← Weather.arrive 1
  expect first = true
  Weather.arrive 2
end Forecast

declare_rulebook "Weather" where
  laws := laws_for% manifest [Forecast.current]
end Weather
