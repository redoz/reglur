import ReglurSpec.Inspect
import ReglurSpec.Decisions
import ReglurSpec.Operations
import ReglurSpec.Attachments
import ReglurSpec.Families
import ReglurSpec.Language

namespace ReglurSpec

/-- The requirements for a well-formed domain, independent of the validator. -/
def Cardinality.possible (bound : Cardinality) : Prop :=
  bound.minimum ≤ bound.maximum.getD bound.minimum

instance (bound : Cardinality) : Decidable bound.possible := by
  unfold Cardinality.possible
  infer_instance

def DomainDefinition.wellFormed (book : DomainDefinition) : Prop :=
  let entityNames := book.entities.map (·.name)
  entityNames.Nodup ∧ (book.relationships.map (·.name)).Nodup
    ∧ (∀ entity ∈ book.entities, entity.identity ∈ entity.fields)
    ∧ (∀ link ∈ book.relationships,
      link.source ∈ entityNames ∧ link.target ∈ entityNames ∧ link.perSource.possible
        ∧ link.perTarget.possible)

instance (book : DomainDefinition) : Decidable book.wellFormed := by
  unfold DomainDefinition.wellFormed
  infer_instance

def ourDomain : DomainDefinition := describe_domain% ReglurSpec

-- A successful check of an empty registry would tell us nothing.
theorem describes_itself
    : (ourDomain.entities.map (·.name)).contains "ReglurSpec.EntityDefinition"
      ∧ (ourDomain.relationships.map (·.name)).contains "ReglurSpec.sourceEntity"
      ∧ (ourDomain.relationships.map (·.name)).contains "ReglurSpec.targetEntity" := by
  decide

#guard Id.run do
  let declared := ourDomain.relationships.map fun r => (r.source, r.name, r.target)
  let links := [
    (``Publication.Actor, ``Publication.pursues, ``Publication.UseCase),
    (``Publication.UseCase, ``Publication.involves, ``Publication.Action),
    (``Publication.Action, ``Publication.governedBy, ``Authoring.Requirement),
    (``Authoring.Proof, ``Authoring.establishes, ``Authoring.Requirement),
    (``Evidence.Evaluation, ``Evidence.evaluates, ``Execution.Observation)
  ]
  return links.all fun (a, r, b) => declared.contains (a.toString, r.toString, b.toString)

theorem our_domain_is_well_formed : ourDomain.wellFormed := by decide

namespace Validation

@[rule "Entity names must be unique."]
def entityNames (book : DomainDefinition) (response : Response) : Prop :=
  response ≠ .rejected → (book.entities.map (·.name)).Nodup

/--
For example, an account can use its account number as its identity only if it declares that field.
-/
@[rule "Each entity must use one of its own fields as its identity."]
def identityField (book : DomainDefinition) (response : Response) : Prop :=
  response ≠ .rejected → ∀ entity ∈ book.entities, entity.identity ∈ entity.fields

@[rule "The validator must accept every well-formed domain."]
def accept (book : DomainDefinition) (response : Response) : Prop :=
  book.wellFormed → response = .accepted

namespace Relationships

@[rule "Relationship names must be unique."]
def relationshipNames (book : DomainDefinition) (response : Response) : Prop :=
  response ≠ .rejected → (book.relationships.map (·.name)).Nodup

@[rule "Each end of a relationship must name a declared entity."]
def endpoints (book : DomainDefinition) (response : Response) : Prop :=
  response ≠ .rejected
    → ∀ relationship ∈ book.relationships,
      relationship.source ∈ book.entities.map (·.name)
        ∧ relationship.target ∈ book.entities.map (·.name)

/-- Either end can omit the maximum. Equal limits specify an exact count. -/
@[rule "If a relationship end has a maximum, the minimum at that end must not exceed it."]
def bounds (book : DomainDefinition) (response : Response) : Prop :=
  response ≠ .rejected
    → ∀ relationship ∈ book.relationships,
      relationship.perSource.possible ∧ relationship.perTarget.possible

end Relationships

open Relationships

def rules := rules_for% [entityNames, identityField, relationshipNames, endpoints, bounds, accept]

@[evidence "For every domain, the six validation rules permit exactly one response."]
theorem answer_is_forced (book : DomainDefinition) (response : Response)
    : (entityNames book response ∧ identityField book response ∧ relationshipNames book response
        ∧ endpoints book response ∧ bounds book response ∧ accept book response)
      ↔ response = (if book.wellFormed then .accepted else .rejected) := by
  unfold entityNames identityField relationshipNames endpoints bounds accept
  constructor
  · rintro ⟨names, identities, links, ends, limits, accepts⟩
    split
    next valid => exact accepts valid
    next invalid =>
      apply Classical.byContradiction
      intro notRejected
      apply invalid
      refine ⟨names notRejected, links notRejected, identities notRejected, ?_⟩
      intro link declared
      obtain ⟨source, target⟩ := ends notRejected link declared
      exact ⟨source, target, limits notRejected link declared⟩
  · intro expected
    subst response
    split
    next valid =>
      obtain ⟨names, links, identities, relationships⟩ := valid
      refine ⟨fun _ => names, fun _ => identities, fun _ => links, ?_, ?_, fun _ => rfl⟩
      · intro _ link declared
        obtain ⟨source, target, _⟩ := relationships link declared
        exact ⟨source, target⟩
      · intro _ link declared
        obtain ⟨_, _, limits⟩ := relationships link declared
        exact limits
    next invalid => simp [invalid]

def expectedResponse (book : DomainDefinition) : Response :=
  if book.wellFormed then .accepted else .rejected

@[evidence "For every domain, the expected response satisfies all six validation rules."]
theorem expectedResponse_correct (book : DomainDefinition)
    : let response := expectedResponse book
      entityNames book response ∧ identityField book response ∧ relationshipNames book response
        ∧ endpoints book response ∧ bounds book response ∧ accept book response :=
  (answer_is_forced book _).mpr rfl

end Validation

structure Model where
deriving DecidableEq

@[handler]
def Model.checkDomain (model : Model) (request : Validation.Validate)
    : Reglur.Outcome Model Response Reglur.Silent := {
  model
  returned := Validation.expectedResponse request.book
  announced := []
}

@[handler]
def Model.decideChapter (model : Model) (request : Decisions.Resolve)
    : Reglur.Outcome Model Response Reglur.Silent := {
  model
  returned := request.answer
  announced := []
}

@[handler]
def Model.publishReport (model : Model) (request : Commands.Publish)
    : Reglur.Outcome Model Response Reglur.Silent := {
  model
  returned := request.answer
  announced := []
}

@[handler]
def Model.runExample (model : Model) (request : Commands.RunScenario)
    : Reglur.Outcome Model Response Reglur.Silent := {
  model
  returned := request.answer
  announced := []
}

@[handler]
def Model.checkExample (model : Model) (request : Commands.CheckLaw)
    : Reglur.Outcome Model Response Reglur.Silent := {
  model
  returned := request.answer
  announced := []
}

declare_actions

def rulebookReader : Reglur.Actor := { role := "Rulebook reader" }

def rulebookAuthor : Reglur.Actor where
  role := "Rulebook author"
  specializes := [rulebookReader]

def participants : Reglur.Participants Action Reglur.Silent where
  system := "Reglur"
  requester _ := some rulebookAuthor.participant
  notification notice := nomatch notice

namespace Goals

def validate : Reglur.UseCase where
  title := "Validate a rulebook"
  actors := [rulebookAuthor]
  intent := "Find mistakes in my domain and conflicting requirements before I rely on the book."
  success := [``Validation.accept]
  guarantees := [``Decisions.conflict, ``Decisions.ambiguous]

def verify : Reglur.UseCase where
  title := "Verify a system"
  actors := [rulebookAuthor]
  intent := "Find out where the system agrees with the rulebook and where it differs."
  success := [``Execution.Observations.responses]
  guarantees := [``Evidence.implementationIdentity, ``Evidence.groupCoverage]
  requirements := [
    ``Commands.auditPasses, ``Commands.casePositions, ``Behaviour.groupAnswer,
    ``Commands.familyRows, ``Evidence.obligation, ``Evidence.outsideGroups
  ]
  extensionPoints := ["the comparison result"]

def publish : Reglur.UseCase where
  title := "Publish a rulebook"
  actors := [rulebookAuthor]
  intent := "Share the same requirements with readers online and in print."
  success := [``Commands.htmlEdition, ``Commands.typstEdition]
  guarantees := [``Publication.printEdition]

end Goals

open Reglur.Scenario

namespace Commands

@[scenario]
def editions : Scenario.Example where
  title := "Publish the online course rulebook for reading and for typesetting."
  illustrates := [``Goals.publish, ``htmlEdition, ``typstEdition]
  steps := do
    expect (← publish .html) = .htmlReport
    expect (← publish .typst) = .typstSource

@[scenario "Adding 3 to 2 gives the expected total and keeps the law.",
  illustrates [Goals.verify, matchesTotal, nondecreasing]]
def expectedTotal : Scenario Unit := do
  expect (← runScenario 5) = .scenarioPassed
  expect (← checkLaw 5) = .lawKept

@[scenario "An unchanged total fails the scenario but keeps the law.",
  illustrates [Goals.verify, differsFromTotal, nondecreasing]]
def unchangedTotal : Scenario Unit := do
  expect (← runScenario 2) = .scenarioFailed
  expect (← checkLaw 2) = .lawKept

@[scenario "A decrease fails the scenario and breaks the law.",
  illustrates [Goals.verify, differsFromTotal, decreased]]
def fallingTotal : Scenario Unit := do
  expect (← runScenario 1) = .scenarioFailed
  expect (← checkLaw 1) = .lawBroken

end Commands

namespace Decisions

@[scenario "With no requirements, the decision is ambiguous.", illustrates [ambiguous]]
def unspecified : Scenario Unit := do
  let answer ← resolve []
  expect answer = .ambiguous

@[scenario "One requirement determines the decision. Repeating that requirement does not change the decision.",
  illustrates [inclusion, omission]]
def agreement : Scenario Unit := do
  let includeIt ← resolve [.includeChapter]
  expect includeIt = .includeChapter
  let omitIt ← resolve [.omitChapter]
  expect omitIt = .omitChapter
  let repeated ← resolve [.includeChapter, .includeChapter]
  expect repeated = .includeChapter

@[scenario "Reversing the requirements does not resolve a conflict.",
  illustrates [Goals.validate, conflict]]
def disagreement : Scenario Unit := do
  let first ← resolve [.includeChapter, .omitChapter]
  expect first = .conflict
  let reversed ← resolve [.omitChapter, .includeChapter]
  expect reversed = .conflict

end Decisions

namespace Validation

@[scenario "Reglur accepts its own domain.", illustrates [Goals.validate, accept]]
def selfValidation : Scenario Unit := do
  let response ← validate ourDomain
  expect response = .accepted

/--
The course domain has two entities and one relationship. Change just one declaration at a time.
-/
def courseDomain : DomainDefinition := describe_domain% Courses

#guard courseDomain.wellFormed && courseDomain.relationships.length == 1

def changeRelationship (change : RelationshipDefinition → RelationshipDefinition)
    : DomainDefinition := {
  courseDomain with
  relationships := courseDomain.relationships.map change
}

@[scenario "Reglur rejects an identity that names a missing field.", illustrates [identityField]]
def missingField : Scenario Unit := do
  let broken := courseDomain.entities.modify 0 fun entity => { entity with identity := "missing" }
  let response ← validate { courseDomain with entities := broken }
  expect response = .rejected

namespace Relationships

@[scenario "Reglur rejects a relationship with an unknown target.", illustrates [endpoints]]
def missingTarget : Scenario Unit := do
  let response ← validate (changeRelationship fun link => { link with target := "Unknown" })
  expect response = .rejected

@[scenario "Reglur accepts a relationship between entities of the same type.",
  illustrates [endpoints]]
def sameKind : Scenario Unit := do
  let response ← validate (changeRelationship fun link => { link with target := link.source })
  expect response = .accepted

@[scenario "Reglur accepts a minimum of 2 with no maximum.", illustrates [bounds]]
def unbounded : Scenario Unit := do
  let response ← validate (changeRelationship fun link => { link with perSource := ⟨2, none⟩ })
  expect response = .accepted

@[scenario "With a maximum of 1, Reglur accepts a minimum of 1 and rejects a minimum of 2.",
  illustrates [bounds]]
def conflictingBounds : Scenario Unit := do
  let withMinimum := fun minimum =>
    changeRelationship fun link => { link with perSource := ⟨minimum, some 1⟩ }
  let equal ← validate (withMinimum 1)
  expect equal = .accepted
  let inverted ← validate (withMinimum 2)
  expect inverted = .rejected

end Relationships
end Validation

@[scenario "Reversing the declaration order leaves the domain valid.",
  illustrates [Validation.accept]]
def reordered : Scenario Unit := do
  let response ←
    validate {
      entities := ourDomain.entities.reverse
      relationships := ourDomain.relationships.reverse
    }
  expect response = .accepted

namespace Validation

@[scenario "Reglur rejects duplicate entity names.", illustrates [entityNames]]
def repeatedEntity : Scenario Unit := do
  let entities := courseDomain.entities
  let response ← validate { courseDomain with entities := entities ++ entities.take 1 }
  expect response = .rejected

namespace Relationships

@[scenario "Reglur rejects duplicate relationship names.", illustrates [relationshipNames]]
def repeatedRelationship : Scenario Unit := do
  let links := courseDomain.relationships
  let response ← validate { courseDomain with relationships := links ++ links }
  expect response = .rejected

@[scenario "At the target end, Reglur rejects a minimum of 1 with a maximum of 0.",
  illustrates [bounds]]
def conflictingTarget : Scenario Unit := do
  let response ← validate (changeRelationship fun link => { link with perTarget := ⟨1, some 0⟩ })
  expect response = .rejected

end Relationships
end Validation
end ReglurSpec
