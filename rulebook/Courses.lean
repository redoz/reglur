import Courses.Scenarios

namespace Courses

def chooseStep (m : Model) : Reglur.Gen Action := do
  let count := m.register.seats.length
  if count < 4 then return .add (1 + (← Reglur.Gen.below 3))
  match m.register.orders.head?.map Order.status with
  | some .submitted => return .paymentReceived 1
  | some .paid =>
    if let code :: _ := m.invitations.codes then return .claim (1 + (← Reglur.Gen.below count)) code
    return .invite "Jo"
  | _ => Reglur.Gen.weighted [(3, pure (.add 2)), (7, pure (.submit 1))]

def enrolment : Reglur.Process Model Action Response where
  title := "Give Jo access to a course"
  flow :=
    .andThen (.step "Order one seat" (.add 1)) <| .andThen (.step "Submit the order" (.submit 1)) <|
      .andThen (.step "Payment is confirmed" (.paymentReceived 1)) <|
        .request "Invite Jo" (.invite "Jo") fun
          | .invited code => .step "Jo claims the seat" (.claim 1 code)
          | _ => .finish

def choices (m : Model) : List (String × Action) :=
  [("Add two seats", .add 2), ("Add ten seats", .add 10)]
    ++ if m.register.orders.isEmpty then [] else [("Submit the order", .submit 1)]

def totalChecks :=
  laws_for% summary [Orders.capacity, Orders.monotone]
    ++ (laws_for% summary [Orders.batchSize]).map fun law => {
      law with
      check := fun seen => do
        let some action := seen.action
          | return none
        let .add _ ← Lean.fromJson? (α := Action) action
          | return none
        law.check seen
    }

def additionChecks :=
  Orders.additions.onAction summary fun (action : Action) before =>
    match action with
    | .add amount => some ⟨⟨amount⟩, before⟩
    | _ => none

def paymentChecks :=
  Orders.Payment.rules.onAction orders fun (action : Action) before =>
    match action with
    | .submit number => some ⟨before, number, .submitted⟩
    | .paymentReceived number => some ⟨before, number, .paid⟩
    | _ => none

def claimChecks :=
  (Enrolment.claims.laws fun seen => do
      let some json := seen.action
        | return none
      let some (seat, code) := Action.input.claim (← Lean.fromJson? json)
        | return none
      let request :=
        Enrolment.Claim.mk seat code (← orders.readView seen.before)
          (← invitations.readView seen.before)
      return some (request, ⟨← Lean.fromJson? seen.returned, ← orders.readView seen.after⟩)).map
    Reglur.Law.forAction

declare_rulebook "Online courses" where
  sourceLink := fun s => Reglur.generatorRevision.map fun rev => s.github "redoz/reglur" rev "rulebook"
  laws := totalChecks ++ additionChecks ++ paymentChecks ++ claimChecks ++
    laws_for% orders [Orders.pricing, Enrolment.exclusive, Enrolment.retained] ++
    domain_laws% orders [belongsTo, Orders.checkout, Enrolment.access]
  participants := participants
  useCases := [Goals.orderSeats, Goals.inviteLearner, Goals.enrol, Goals.reminders]
  processes := [enrolment, .explore "How many seats can I order?" choices]
  processDepth := 5
  fieldFormats := [(``Seat.price, fun cents => s!"€{cents / 100}.{cents / 10 % 10}{cents % 10}")]
  pickAction := chooseStep
  randomScenarios := 100
  shortest := 2
  longest := 10

#eval rulebook.check
#guard rulebook.rulesBreakLaws.isEmpty
#guard (rulebook.accepts enrolment
    [.add 1, .submit 1, .paymentReceived 1, .invite "Jo", .claim 1 1]).toOption
  == some true

end Courses
