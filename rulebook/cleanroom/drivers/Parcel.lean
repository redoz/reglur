import Reglur

namespace Parcel

structure Model where
  scanned : Nat := 0
deriving DecidableEq

@[fixture]
def Model.load_batch (m : Model) (size : Nat) : Reglur.Outcome Model Nat String :=
  ⟨size, [], {m with scanned := size}⟩

@[action]
def Model.readHTTPCode (m : Model) (parcelID : String) (useCache : Bool) :
    Reglur.Outcome Model Nat String :=
  ⟨m.scanned, if useCache then [] else [parcelID], m⟩

@[action]
def Model.scan2DLabel (m : Model) : Reglur.Outcome Model Nat String :=
  ⟨m.scanned, [], ⟨m.scanned + 1⟩⟩

declare_actions

structure Reading where
  scanned : Nat
deriving Lean.FromJson

@[observer]
def rack2View : Reglur.Observer Model Reading where
  name := "second rack"
  sees m := ⟨m.scanned⟩

declare_rulebook "Parcel"
end Parcel
