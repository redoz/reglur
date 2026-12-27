import Courses.Domain

namespace Courses.Enrolment

chapter "Sharing access" where
  description := "After payment, a team administrator invites learners. Each invitation gives access to one seat. The first learner to claim a seat keeps it."

@[lifecycle Seat.allocation]
def access : Reglur.Lifecycle Allocation where
  initial := .available
  terminal := [.claimed]
  transitions := [(.available, .claimed)]

@[rule "A repeat invitation must return the original code"]
def repeatInvitation (previous : Invitation) (response : Response) : Prop :=
  response = .invited previous

structure Claim where
  seat : Nat
  code : Invitation
  before : Register
  issued : Invitations

def Claim.chosen (c : Claim) := c.before.seats.find? (·.number == c.seat)

def Claim.ready (c : Claim) : Bool :=
  c.issued.codes.contains c.code && ! c.before.seats.any (·.invitation == some c.code)
    && c.chosen.any (·.allocation == .available)

@[rule "Enrolment requires an unused invitation and an available seat."]
def eligible (c : Claim) (result : Reglur.Effect Register Response) : Prop :=
  (result.returned matches .enrolled _) → c.ready = true

@[rule "The learner receives the chosen seat under their invitation."]
def enrolled (c : Claim) (result : Reglur.Effect Register Response) : Prop :=
  c.ready = true
    → result.returned = .enrolled c.seat
      ∧ ∃ seat ∈ result.after.seats,
        seat.number = c.seat ∧ seat.allocation = .claimed ∧ seat.invitation = some c.code

@[rule "A refusal leaves every seat and its invitation unchanged."]
def refused (c : Claim) (result : Reglur.Effect Register Response) : Prop :=
  c.ready = false → result.after.seats = c.before.seats

def claims := rules_for% [eligible, enrolled, refused]

abbrev Result := Reglur.Outcome Register Response Notice

/--
Check the invitation first. In particular, when a learner asks for their
own seat again, tell them they are already enrolled.
-/
@[rule "Refuse unknown and used invitations before checking for a missing or occupied seat."]
def reply (c : Claim) (result : Result) : Prop :=
  result.returned
    = if c.code ∉ c.issued.codes then
        .invalidInvitation
      else if c.before.seats.any (·.invitation == some c.code) then
        .alreadyEnrolled
      else
        match c.chosen with
        | none => .missing
        | some s => if s.allocation = .claimed then .seatTaken else .enrolled c.seat

@[rule "Assign only the chosen seat on enrolment. Otherwise keep the register unchanged."]
def allocation (c : Claim) (result : Result) : Prop :=
  result.model
    = match result.returned, c.chosen with
      | .enrolled _, some s =>
        let claimed := { s with allocation := .claimed, invitation := some c.code }
        { c.before with seats := c.before.seats.replace s claimed }
      | _, _ => c.before

@[rule "Claiming a seat sends no announcement."]
def silent (_ : Claim) (result : Result) : Prop := result.announced = []

def outcomes := rules_for% [reply, allocation, silent]

@[decision "A claim determines the reply, the course register and all announcements."]
def enrolment : Reglur.Decision outcomes := by derive_decision

@[evidence "The enrolment decision satisfies all three claim rules."]
theorem enrolmentClaims (c : Claim)
    : let result := enrolment.determine c
      let effect : Reglur.Effect Register Response := ⟨result.returned, result.model⟩
      eligible c effect ∧ enrolled c effect ∧ refused c effect := by
  have h := enrolment.sound c
  simp [outcomes, Reglur.Rules.permits, -List.any_eq_true] at h
  obtain ⟨reply, allocation, _⟩ := h
  simp only [reply, allocation]
  by_cases issued : c.code ∈ c.issued.codes
    <;> cases used : c.before.seats.any (·.invitation == some c.code)
    <;> simp [eligible, enrolled, refused, Claim.ready, issued, used]
  cases chosen : c.chosen with
  | none => simp
  | some s =>
    cases status : s.allocation <;> simp [status]
    have number := List.find?_some chosen
    have replaced (seats : List Seat) (old new : Seat) (mem : old ∈ seats)
        : new ∈ seats.replace old new := by
      induction seats <;> grind
    exact ⟨_, replaced _ _ _ (List.mem_of_find?_eq_some chosen), eq_of_beq number, rfl, rfl⟩

def context := (orders.context fun (seat, code) => Claim.mk seat code).reading invitations

#guard Id.run do
  let seat : Seat := { number := 1, orderNumber := 1 }
  let before := Register.mk [⟨1, .paid⟩] [seat]
  let after := { before with seats := [{ seat with allocation := .claimed, invitation := some 1 }] }
  let invited := claims.permits ⟨1, 1, before, { codes := [1] }⟩
  let unknown := claims.permits ⟨1, 1, before, {}⟩
  let own : Claim := ⟨1, 1, after, { codes := [1] }⟩
  return invited ⟨.enrolled 1, after⟩ && ! invited ⟨.enrolled 1, before⟩
    && unknown ⟨.invalidInvitation, before⟩ && ! unknown ⟨.invalidInvitation, after⟩
    && ! unknown ⟨.enrolled 1, before⟩ && claims.permits own ⟨.seatTaken, after⟩
    && ! outcomes.permits own ⟨.seatTaken, [], after⟩

@[invariant "Each claimed seat must have an invitation. Each invitation can claim at most one seat."]
def exclusive (r : Register) : Prop :=
  (r.seats.filterMap (·.invitation)).Nodup
    ∧ ∀ s ∈ r.seats, s.allocation = .claimed ↔ s.invitation.isSome

@[transition "A learner must keep the seat they claimed"]
def retained (before after : Register) : Prop :=
  ∀ s ∈ before.seats, s.allocation = .claimed → s ∈ after.seats

namespace History
@[transition "Keep every invitation issued for this order"]
def kept (before after : Invitations) : Prop := ∀ code ∈ before.codes, code ∈ after.codes

@[evidence "Issuing a new code preserves all earlier invitations"]
theorem issue (d : Invitations) (code : Invitation)
    : kept d { d with codes := d.codes ++ [code] } := fun _ h =>
  List.mem_append_left _ h
end History
end Courses.Enrolment
