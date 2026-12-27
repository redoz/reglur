import Lean

/-!
# For the tests

    #fails_with "part of the message"
      some commands
    #end

passes when the commands between the two lines report an error whose message
contains the text, and fails the build otherwise. Whatever the commands
defined is thrown away afterwards, so one file can try several mistakes.
-/

namespace ReglurTests

open Lean Elab Command

syntax (name := failsWith) "#fails_with " str command* "#end" : command

elab_rules : command
  | `(#fails_with $expected $commands* #end) => do
    let before ← get
    modify fun state => { state with messages := {} }
    for command in commands do
      try
        elabCommand command
      catch problem =>
        logException problem
    let after ← get
    -- Retain tactic execution information for Lean's unreachable-tactic linter.
    set { before with infoState := after.infoState }
    let errors ←
      after.messages.toList.filterMapM fun message => do
        if message.severity == .error then return some (← message.data.toString) else return none
    if errors.isEmpty then
      throwError "expected an error containing {repr expected.getString}, but there was none"
    unless errors.any fun text => (text.splitOn expected.getString).length > 1 do
      throwError "expected an error containing {repr expected.getString}, but got:\
        \n\
        \n{"\n\n".intercalate errors}"

end ReglurTests
