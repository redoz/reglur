namespace Board
open Lean Reglur.Scenario

-- Each entry specifies an entire set of surviving digits, not one witness.
def report (responses : List Nat) (notices : Option (List Nat)) (digit : Option Nat) : Json :=
  let views := digit.toList.map fun d =>
    Json.mkObj [("observer","board"), ("view",Json.mkObj [("digit",toJson d)])]
  let single := responses.length == 1
  Json.mkObj [(if single then "performed" else "performedTogether",
    Json.mkObj [("returned",if single then toJson responses.head! else toJson responses),
      ("announced",toJson notices), ("sightings",toJson views)])]

def readBack (digit : Nat) := report [digit] (some []) (some digit)

def cases : List (Nat × List Json × List (List Nat)) :=
  let hidden := report [4,7] none none
  [(0, [hidden, readBack 4, readBack 4], [[4,7],[4],[4]]),
   (0, [hidden, readBack 7, readBack 7], [[4,7],[7],[7]]),
   (0, [hidden, readBack 7, readBack 4], [[4,7],[7],[]]),
   (0, [hidden, report [4] none (some 7)], [[4,7],[]]),
   (0, [report [4,7] (some [7,4]) none, readBack 7], [[4],[]]),
   (0, [report [4,7] (some []) none], [[]]),
   (1, [report [4,7] none (some 4)], [[4]]),
   (1, [report [4,7] (some [4,7]) (some 4)], [[]]),
   (1, [report [7,4] (some [7,4]) (some 4)], [[]]),
   (2, [report [1,0] (some []) (some 2)], [[2]]),
   (2, [report [0,0] none (some 2)], [[]]),
   (3, [hidden, report [7,8] none (some 8)], [[4,7],[8]]),
   (3, [hidden, report [4,4] none (some 5)], [[4,7],[5]]),
   (3, [hidden, report [4,7] none (some 5)], [[4,7],[]]),
   (4, [report [2] (some [2]) (some 2), report [9,2] (some [2,9]) (some 9)], [[2],[9]]),
   (5, [report (List.replicate 12 0) none (some 0)], [[0]])]

def invalid : List (Scenario Unit) := [
  (do race; expect (← see screen).digit = 7),
  (do race; write (← see screen).digit),
  (do race; if (← see screen).digit = 4 then quickly readDigit else readDigit),
  (do race; expect (← returned) = 4),
  (do race; expect (← announced) = [4,7]),
  (together do write 1),
  (together do race; write 1),
  (together do let d ← write 4; write d),
  (together (times 12 (increment : Scenario Unit)))]

-- ADAPTER

#eval show IO Unit from do
  let scripts ← IO.ofExcept scriptsForBoard
  for (index, replies, expected) in cases do
    let some steps := scripts[index]? | throw (IO.userError "missing script")
    unless steps.length ≥ replies.length && replies.length == expected.length do
      throw (IO.userError "wrong number of steps")
    let mut models := [rulebook.start]
    for step in steps, reply in replies, digits in expected do
      models ← IO.ofExcept (advance models step reply)
      let actual := (models.map (·.digit)).mergeSort
      unless actual == digits do
        throw (IO.userError s!"{reply.compress}: wanted {digits}, got {actual}")
  for body in invalid, i in [:invalid.length] do
    unless rejected body do throw (IO.userError s!"accepted invalid scenario {i}")
  let text ← IO.FS.readFile "../.lake/independent/vectors.json"
  let vectors : List (Option (List Nat) × Option Nat × List Nat × List Nat) ←
    IO.ofExcept (Json.parse text >>= fromJson?)
  let some (hidden :: read :: _) := scripts[0]? | throw (IO.userError "missing delayed read")
  let some [visible] := scripts[1]? | throw (IO.userError "missing immediate read")
  for (notices,display,reads,expected) in vectors do
    let group := if display.isSome then visible else hidden
    let mut models ← IO.ofExcept (advance [rulebook.start] group (report [4,7] notices display))
    for d in reads do
      if models.isEmpty then break
      models ← IO.ofExcept (advance models read (readBack d))
    unless (models.map (·.digit)).mergeSort == expected do
      throw (IO.userError s!"wrong survivors for {notices}, {display}, {reads}: expected {expected}")
  IO.println s!"{vectors.length} report combinations matched the proved last-writer rule"
  IO.println s!"{cases.length} replay traces and {invalid.length} invalid recordings checked"
end Board
