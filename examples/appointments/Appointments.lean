import Reglur
import Appointments.Rules
import Appointments.Laws
import Appointments.Scenarios
import Appointments.Outside

namespace Appointments

/-- The rulebook for booking appointments: this is what the tool is given. It
gathers the actions, the observers and the scenarios from the other files. -/
declare_rulebook "appointments" where
  participants := participants
  pickAction := pickNextAction
  randomScenarios := 100
  laws := outsideLaws

end Appointments
