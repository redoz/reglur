import Reglur
import EditHistory.Project
import EditHistory.Rules
import EditHistory.Laws
import EditHistory.Scenarios

namespace EditHistory

/-- The rulebook for SMIRA's edit history: this is what the tool is given. It
gathers the actions, the observers and the scenarios from the other files. -/
declare_rulebook "edit history" where
  pickAction := pickNextAction
  randomScenarios := 80

end EditHistory
