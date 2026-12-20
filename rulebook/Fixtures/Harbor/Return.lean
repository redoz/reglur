import Fixtures.Harbor.Registry

namespace Harbor
open Registry

namespace Registry
@[invariant "The register identifies every boat and berth"]
def identified (r : Register) : Prop := domain_valid% r []

@[invariant "Every boat has its own berth"]
def allocated (r : Register) : Prop := domain_valid% r [assigned]
end Registry

def Model.move (m : Model) (boat : String) (target : Position) :
    Reglur.Outcome Model Bool String :=
  let boats := m.register.boats.map fun b =>
    if b.name = boat then { b with position := target } else b
  let next : Register := {m.register with boats}
  if next = m.register then ⟨false,[],m⟩
  else ⟨true,[boat],⟨next⟩⟩

namespace Voyages
@[action "return on {boat}"]
def arrive (m : Model) (boat : String) := m.move boat .berthed
end Voyages
end Harbor
