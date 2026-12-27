import Courses.Orders
import Courses.Enrolment

namespace Courses

namespace Orders

@[handler]
def addSeats (m : Model) (request : Add) : Outcome :=
  let before := summary.sees m
  let response := (Request.mk request before).response
  match response with
  | .added total groupRate =>
    let seats :=
      (List.range total).map fun i => {
        number := i + 1
        orderNumber := 1
        price := if groupRate then 4000 else 5000
        : Seat
      }
    let register := Register.mk [{ number := 1 }] seats
    let discount := if before.total < 4 && groupRate then [Notice.groupRateApplied] else []
    ⟨response, .added :: discount, { m with register }⟩
  | _ => ⟨response, [], m⟩

@[fixture "a paid order for one seat"]
def paidOrder (_ : Model) : Outcome :=
  let register := Register.mk [⟨1, .paid⟩] [{ number := 1, orderNumber := 1 }]
  ⟨.paid, [], { register }⟩

namespace Payment
def change (m : Model) (number : Nat) (target : Status) : Outcome :=
  let r : Request := ⟨m.register, number, target⟩
  let notices := if r.response = .paid then [Notice.paymentConfirmed] else []
  ⟨r.response, notices, { m with register := r.result }⟩

@[action "submit order {number}"]
def submit (m : Model) (number : Nat) : Outcome := change m number .submitted

@[event "payment confirmed for order {number}"]
def paymentReceived (m : Model) (number : Nat) : Outcome := change m number .paid
end Payment
end Orders

namespace Enrolment.Service

@[action "invite {learner} to the course"]
def invite (m : Model) (learner : Learner) : Outcome :=
  if !(m.register.orders.any (·.status == .paid)) then
    ⟨.paymentRequired, [], m⟩
  else
    let code : Invitation := ⟨m.learners.idxOf learner + 1⟩
    if learner ∈ m.learners then
      ⟨.invited code, [], m⟩
    else
      let invitations := { m.invitations with codes := m.invitations.codes ++ [code] }
      ⟨.invited code, [.invited code], { m with invitations, learners := m.learners ++ [learner] }⟩

@[action "claim seat {seat} with invitation {code}"]
def claim (m : Model) (seat : Nat) (code : Invitation) : Outcome :=
  let seats := m.register.seats
  if code ∉ m.invitations.codes then
    ⟨.invalidInvitation, [], m⟩
  else if seats.any (·.invitation == some code) then
    ⟨.alreadyEnrolled, [], m⟩
  else
    match seats.find? (·.number == seat) with
    | none => ⟨.missing, [], m⟩
    | some s =>
      if s.allocation = .claimed then
        ⟨.seatTaken, [], m⟩
      else
        let updated := { s with allocation := .claimed, invitation := some code }
        ⟨.enrolled seat, [], { m with register.seats := seats.replace s updated }⟩

@[action "send invitation reminders after {days} days"]
def setReminder (m : Model) (days : Nat) : Outcome :=
  ⟨.reminder days, [.reminderChanged days], { m with invitations.reminderDays := days }⟩

@[action "check the reminder delay"]
def checkReminder (m : Model) : Outcome := ⟨.reminder m.invitations.reminderDays, [], m⟩

end Enrolment.Service

declare_actions
deriving instance Lean.FromJson for Action

def administrator : Reglur.Actor := { role := "Team administrator" }
def learner : Reglur.Actor := { role := "Learner" }

def participants : Reglur.Participants Action Notice where
  system := "Online courses"
  requester
    | .paidOrder | .paymentReceived _ => none
    | .claim .. => some learner.participant
    | _ => some administrator.participant
  notification notice :=
    let admin := administrator.participant
    match notice with
    | .invited _ => ⟨learner.participant, "Course invitation"⟩
    | .added => ⟨admin, "Seats added"⟩
    | .groupRateApplied => ⟨admin, "Group rate applied"⟩
    | .paymentConfirmed => ⟨admin, "Payment confirmed"⟩
    | .reminderChanged n => ⟨admin, s!"Reminder after {n} days"⟩

end Courses
