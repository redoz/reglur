import ReglurSpec.Domain

namespace ReglurSpec.Commands

@[rule "When the requested format is HTML, Reglur must generate an HTML report."]
def htmlEdition (request : Publish) (response : Response) : Prop :=
  request.format = .html → response = .htmlReport

@[rule "When the requested format is Typst, Reglur must generate Typst source."]
def typstEdition (request : Publish) (response : Response) : Prop :=
  request.format = .typst → response = .typstSource

@[rule "When the final total is 5, Add twice must pass."]
def matchesTotal (request : RunScenario) (response : Response) : Prop :=
  request.finalTotal = 5 → response = .scenarioPassed

@[rule "When the final total differs from 5, Add twice must fail."]
def differsFromTotal (request : RunScenario) (response : Response) : Prop :=
  request.finalTotal ≠ 5 → response = .scenarioFailed

@[rule "When the final total is at least 2, the observations must keep the order total law."]
def nondecreasing (request : CheckLaw) (response : Response) : Prop :=
  2 ≤ request.finalTotal → response = .lawKept

@[rule "When the final total is less than 2, the observations must break the order total law."]
def decreased (request : CheckLaw) (response : Response) : Prop :=
  request.finalTotal < 2 → response = .lawBroken

def publicationRules := rules_for% [htmlEdition, typstEdition]
def scenarioRules := rules_for% [matchesTotal, differsFromTotal]
def lawRules := rules_for% [nondecreasing, decreased]

@[decision "An HTML request permits only an HTML report. A Typst request permits only Typst source."]
def editionDetermined : Reglur.Decision publicationRules := by derive_decision

@[decision "With a final total of 5, Add twice passes. With any other total, it fails."]
def scenarioDetermined : Reglur.Decision scenarioRules := by derive_decision

@[decision "A final total of 2 or more keeps the order total law. A smaller total breaks it."]
def lawDetermined : Reglur.Decision lawRules := by derive_decision

#guard publicationRules.permits ⟨.typst⟩ .typstSource
#guard scenarioRules.permits ⟨4⟩ .scenarioFailed && lawRules.permits ⟨4⟩ .lawKept
#guard ! lawRules.permits ⟨1⟩ .lawKept

end ReglurSpec.Commands
