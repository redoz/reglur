import ReglurSpec.Concurrency

open Lean ReglurSpec.Execution.Concurrency

-- Produce expected sets from the proved specification, in a third process.
#eval show IO Unit from do
  let mut vectors := #[]
  for notices in [none, some [], some [4,7], some [7,4], some [4], some [4,7,4]] do
    for display in [none, some 4, some 7, some 9] do
      for reads in [[], [4], [7], [9], [4,7], [7,4], [4,4], [7,7]] do
        let expected := candidates ⟨notices,display,reads⟩
        vectors := vectors.push (toJson (notices,display,reads,expected))
  IO.println (Json.arr vectors).compress
