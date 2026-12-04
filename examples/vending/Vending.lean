import Reglur
import Vending.Coins
import Vending.Rules
import Vending.Laws
import Vending.Scenarios

namespace Vending

/-- The rulebook for the vending machine: this is what the tool is given. It
gathers the actions, the observers and the scenarios from the other files. -/
declare_rulebook "vending machine" where
  pickAction := pickNextAction
  randomScenarios := 100

end Vending
