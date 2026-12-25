import Reglur
import Admission.Rules
import Admission.Scenarios
import Admission.Outside
import Admission.Laws

namespace Admission

/-- The rulebook for which of Raun's scenarios may run at the same time. -/
declare_rulebook "admission" where
  pickAction := pickNextAction
  randomScenarios := 200
  shortest := 3
  longest := 14
  laws := outsideLaws

end Admission
