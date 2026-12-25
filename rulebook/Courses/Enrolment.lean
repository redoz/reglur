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
