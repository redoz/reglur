import Fixtures.Harbor.Departures
import Fixtures.Harbor.Arrivals
import Fixtures.Harbor.Review

namespace Harbor
declare_rulebook "Harbor" where
  laws := laws_for% manifest [Registry.allocated,Voyages.Outbound.Policy.startsAlongside]
end Harbor
