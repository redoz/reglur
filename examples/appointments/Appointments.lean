import Reglur
import Appointments.Rules
import Appointments.Laws
import Appointments.Scenarios
import Appointments.Outside

namespace Appointments

/-- The choices concern one half-hour slot. The ordinary handlers decide
whether it is available and what, if anything, the customer must receive. -/
def booking : Reglur.Process Model Action where
  title := "Booking a half-hour appointment"
  limit := 4
  choices model history :=
    let morning := halfHourAt 9 0
    let search := ("Look for 30 minutes today from 09:00", Action.search today 30 opens)
    let todaySlot := ("Jane requests 09:00 today", Action.book "Jane" morning)
    let cancel := fun (number : BookingNumber) =>
      ("Jane asks to cancel", Action.cancel "Jane" number)
    match history with
    | [] => [("Jane requests 09:00 tomorrow", .book "Jane" (tomorrow morning)),
             search, todaySlot, ("Jane requests 09:10 today", .book "Jane" (halfHourAt 9 10))]
    | [.search ..] => [todaySlot, ("Omar requests 09:00 today first", .book "Omar" morning)]
    | [.search .., .book who _] => if who == "Omar" then [todaySlot] else []
    | [.search .., .book .., .book ..] => [search]
    | _ =>
      match model.bookings with
      | [b] =>
        match history.getLast? with
        | some (.book ..) =>
          [cancel b.number, ("Omar asks to cancel Jane’s booking", .cancel "Omar" b.number),
           ("59 minutes pass", .wait 59)]
        | some (.wait 59) => [cancel b.number, ("One more minute passes", .wait 1)]
        | some (.wait 1) => [cancel b.number, ("24 hours pass", .wait (hours 24))]
        | some (.cancel ..) => [cancel b.number]
        | _ => []
      | _ => if history.length == 2 then [("24 hours pass", .wait (hours 24))] else []

/-- The rulebook for booking appointments: this is what the tool is given. It
gathers the actions, the observers and the scenarios from the other files. -/
declare_rulebook "appointments" where
  participants := participants
  processes := [booking]
  pickAction := pickNextAction
  randomScenarios := 100
  laws := outsideLaws

end Appointments
