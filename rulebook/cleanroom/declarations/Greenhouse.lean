import Reglur

namespace Greenhouse

@[value]
inductive Phase where
  | dry | watered
deriving DecidableEq, Lean.FromJson

@[entity number]
structure Bed where
  number : Nat
  phase : Phase
deriving Lean.FromJson

@[entity code]
structure Zone where
  code : Nat
deriving Lean.FromJson

@[relationship .manyToOne]
def located (bed : Bed) (zone : Zone) : Prop := bed.number = zone.code

instance (bed : Bed) (zone : Zone) : Decidable (located bed zone) := by
  unfold located
  infer_instance

@[relationship (per bed := .any) (per zone := .any)]
def near (bed : Bed) (zone : Zone) : Prop := bed.number ≤ zone.code

@[lifecycle Bed.phase]
def watering : Reglur.Lifecycle Phase where
  initial := .dry
  terminal := [.watered]
  transitions := [(.dry,.watered)]

@[domain]
structure Garden where
  beds : List Bed
  zones : List Zone
deriving Lean.FromJson

@[domain]
structure MapOnly where
  zones : List Zone
deriving Lean.FromJson

def survey : Reglur.Observer Garden Garden where
  name := "survey"
  sees := id

def planted (g : Garden) : Prop := domain_valid% g [located]
def tended (a b : Garden) : Prop := domain_step% a b [watering]
def checks : List Reglur.Law := domain_laws% survey [watering, located, near]

example (g : Garden) : domain_step% g ⟨[],[]⟩ [watering] := by
  simp [Reglur.Domain.follows]

example (g : Garden) : domain_valid% g [near] ↔ domain_valid% g [] := Iff.rfl

end Greenhouse
