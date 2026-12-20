import Fixtures.Harbor.Sailing
import Fixtures.Harbor.Return

namespace Harbor
namespace Voyages
chapter "Voyages"

@[handler]
def castOff (m : Model) (request : Outbound.Depart) := m.move request.boat .sailing
end Voyages

declare_actions
end Harbor
