import Reglur

namespace Archive

structure Model where
  stored : Bool := false
deriving DecidableEq

@[action]
def Model.URLLine (m : Model) (lineNo : Int) : Reglur.Outcome Model Bool String :=
  ⟨m.stored, [toString lineNo], m⟩

@[action]
def Model.fetchURL (m : Model) (files : List String) : Reglur.Outcome Model Bool String :=
  ⟨m.stored, files, m⟩

@[action]
def Model.put_item (m : Model) (item : Option String) : Reglur.Outcome Model Bool String :=
  ⟨m.stored, item.toList, ⟨true⟩⟩

declare_actions

structure Index where
  stored : Bool
deriving Lean.FromJson

@[observer]
def indexAPI : Reglur.Observer Model Index where
  name := "file index"
  sees m := ⟨m.stored⟩

declare_rulebook "Archive"
end Archive
