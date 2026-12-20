import Reglur

namespace Folders

structure Contents (α : Type) where
  children : List α

structure Shortcut (α : Type) where
  target : Option α

inductive Entry where
  | folder (items : Contents Entry)
  | link (destination : Shortcut Entry)

def samples : List Entry :=
  [.folder ⟨[]⟩, .link ⟨none⟩,
   .folder ⟨[.link ⟨some (.folder ⟨[]⟩)⟩, .link ⟨none⟩]⟩]

structure Model where
  ready : Bool := true
deriving DecidableEq

@[action]
def Model.browse (m : Model) (item : Nat) : Reglur.Outcome Model Entry Entry :=
  let entry := samples[item]?.getD (.folder ⟨[]⟩)
  ⟨entry, [entry], m⟩

declare_actions
declare_rulebook "Folders"
end Folders
