import Reglur

/-!
# How long the runner waits

The soonest of the limits is the one that counts, the driver is told how long
it has, and a scenario that ran out of time reads differently from one that
failed.
-/

namespace ReglurTests.Limits

open Lean Reglur

def limits : Limits := { step := 5000, scenario := 60000 }

-- A step's own limit, when the scenario has plenty of time left.
#guard (limits.deadline 1000 61000).due == 6000
#guard (limits.deadline 1000 61000).why == "no answer within 5 seconds, so the driver was stopped"

-- The scenario's limit, when that comes sooner.
#guard (limits.deadline 58000 61000).due == 61000
#guard (limits.deadline 58000 61000).why
  == "the scenario took longer than 60 seconds, so the driver was stopped"

-- The run's limit, when that comes soonest of all.
#guard ({ limits with runBy := some 2000 }.deadline 1000 61000).due == 2000
#guard ({ limits with runBy := some 2000 }.deadline 1000 61000).why
  == "the run took longer than it was given, so the driver was stopped"
#guard ({ limits with runBy := some 900000 }.deadline 1000 61000).due == 6000

-- The driver is told how long it has, inside the request.
#guard (withBudget (Json.mkObj [("perform", Json.mkObj [("action", "cancel"), ("thorough", true)])])
    5000).compress
  == "{\"perform\":{\"action\":\"cancel\",\"thorough\":true,\"within\":5000}}"
-- A request that is only a word has nowhere to put it, and stays as it is.
#guard (withBudget (Json.str "stop") 5000).compress == "\"stop\""

def cut : CutShort := {
  script := "paying the exact price"
  run := "k7f3q2-002"
  step := 3
  steps := 8
  action := "select slot 1"
  why := "no answer within 5 seconds, so the driver was stopped"
}

#guard cut.describe
  == "CUT SHORT  paying the exact price   (run k7f3q2-002)\n"
    ++ "      step 3 of 8: select slot 1\n"
    ++ "      no answer within 5 seconds, so the driver was stopped"

-- One that never got as far as its first step.
#guard ({ cut with step := 0, action := "" }.describe.splitOn "\n")[1]! == "      at the start"

end ReglurTests.Limits
