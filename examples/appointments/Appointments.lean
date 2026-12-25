import Reglur
import Appointments.Rules
import Appointments.Laws
import Appointments.Scenarios
import Appointments.Outside

namespace Appointments

/--
Sample two times and both customers for each existing booking.
The calendar supplies the numbers. No input predicts the answer.
-/
def appointmentInputs (model : Model) : List (String × Action) :=
  let morning := halfHourAt 9 0
  [
    ("Jane requests 09:00 tomorrow", .book "Jane" (tomorrow morning)),
    ("Jane requests 09:00 today", .book "Jane" morning),
    ("One hour passes", .wait (hours 1))
  ] ++ model.bookings.flatMap fun b => [
    ("Jane asks to cancel booking " ++ toString b.number.index, .cancel "Jane" b.number),
    ("Omar asks to cancel booking " ++ toString b.number.index, .cancel "Omar" b.number)
  ]

/-- Follow one offer. The competing request is optional and uses the same slot. -/
def offer : Reglur.Process Model Action Returned where
  title := "Booking the first opening offered"
  flow :=
    .request "Look for 30 minutes today from 09:00" (.search today 30 opens) fun
      | .offered (slot :: _) =>
        .andThen (.optional (.step "Omar requests the opening first" (.book "Omar" slot)))
          (.request "Jane requests the opening" (.book "Jane" slot) fun
            | .refused _ => .optional (.step "Look again" (.search today 30 opens))
            | _ => .finish)
      | _ => .finish

/-- The rulebook for booking appointments: this is what the tool is given. It
gathers the actions, the observers and the scenarios from the other files. -/
declare_rulebook "appointments" where
  sourceLink := fun s => Reglur.generatorRevision.map fun rev => s.github "redoz/reglur" rev "examples/appointments"
  participants := participants
  processes := [.explore "What can happen at 09:00?" appointmentInputs, offer]
  processDepth := 3
  pickAction := pickNextAction
  randomScenarios := 100
  laws := outsideLaws

-- A competing customer may take the offered slot. Only after the refusal
-- can Jane search again in this flow, beyond the three displayed steps.
#guard Id.run do
  let search := Action.search today 30 opens
  let jane := Action.book "Jane" (halfHourAt 9 0)
  let omar := Action.book "Omar" (halfHourAt 9 0)
  return (rulebook.accepts offer [search, omar]).toOption == some false
    && (rulebook.accepts offer [search, jane]).toOption == some true
    && (rulebook.accepts offer [search, jane, search]).toOption == some false
    && (rulebook.accepts offer [search, omar, jane, search]).toOption == some true

end Appointments
