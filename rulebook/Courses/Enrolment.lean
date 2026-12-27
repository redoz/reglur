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

def Claim.ready (c : Claim) : Bool :=
  c.issued.codes.contains c.code && ! c.before.seats.any (·.invitation == some c.code)
    && c.before.seats.any fun s => s.number == c.seat && s.allocation == .available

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

#guard Id.run do
  let seat : Seat := { number := 1, orderNumber := 1 }
  let before := Register.mk [⟨1, .paid⟩] [seat]
  let after := { before with seats := [{ seat with allocation := .claimed, invitation := some 1 }] }
  let invited := claims.permits ⟨1, 1, before, { codes := [1] }⟩
  let unknown := claims.permits ⟨1, 1, before, {}⟩
  return invited ⟨.enrolled 1, after⟩ && ! invited ⟨.enrolled 1, before⟩
    && unknown ⟨.invalidInvitation, before⟩ && ! unknown ⟨.invalidInvitation, after⟩
    && ! unknown ⟨.enrolled 1, before⟩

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
