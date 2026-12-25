import Lean

/-!
Regenerate the shared identifier tables for `ReglurSpec.Vocabulary.unicodeName`.
Extract https://www.unicode.org/Public/zipped/15.1.0/UCD.zip into a directory.
Archive SHA-256: `cb1c663d053926500cd501229736045752713a066bd75802098598b7a7056177`.

From the repository root, run `lean --run tools/IdentifierData.lean <directory>`
to check the committed tables, or append `--write` to replace them.
-/

open System

private def hex (s : String) : IO Nat := do
  let some n := Lean.Syntax.decodeNatLitVal? ("0x" ++ s)
    | throw <| IO.userError s!"Invalid Unicode code point: {s}"
  return n

private def records (dir : FilePath) (name : String) : IO (Array (List String)) := do
  let lines ← IO.FS.lines (dir / (name ++ ".txt"))
  unless lines[0]? == some s!"# {name}-15.1.0.txt" do
    throw <| IO.userError s!"Expected {name}.txt from Unicode 15.1.0"
  return lines.filterMap fun line =>
    let data := (line.takeWhile (· != '#')).trimAscii
    if data.isEmpty then
      none
    else
      some ((data.toString.splitOn ";").map (·.trimAscii.toString))

private def property (rows : Array (List String)) (name : String) : IO (Std.HashSet Nat) := do
  let mut points := {}
  for row in rows do
    let range :: key :: _ := row
      | continue
    if key != name then continue
    let (first, last) ←
      match range.splitOn ".." with
      | [a] => pure (a, a)
      | [a, b] => pure (a, b)
      | _ => throw <| IO.userError s!"Invalid range: {range}"
    for c in [(← hex first):(← hex last) + 1] do
      points := points.insert c
  if points.isEmpty then throw <| IO.userError s!"Missing Unicode property: {name}"
  return points

private structure Properties where
  start : Std.HashSet Nat
  continuation : Std.HashSet Nat
  upper : Std.HashSet Nat
  lower : Std.HashSet Nat
  -- These scalars change under NFC, even when they occur alone.
  excluded : Std.HashSet Nat

private def kind (p : Properties) (c : Nat) (category : String) : Option String := do
  if c == '_'.toNat then return "_"
  guard (! p.excluded.contains c)
  if p.start.contains c && (category.startsWith "L" || category == "Nl") then
    return
      if p.upper.contains c then
        "U"
      else if p.lower.contains c then
        "L"
      else
        "A"
  guard (p.continuation.contains c)
  match category with
  | "Nd" => return "D"
  | "Mn" | "Mc" => return "M"
  | _ => none

-- A displacement lets consecutive scalars with the same case change share a row.
private def mapping (c : Nat) (s : String) : IO String := do
  if s.isEmpty then return "0"
  match ← (s.splitOn " ").mapM hex with
  | [n] => return toString (Int.ofNat n - Int.ofNat c)
  | ns => return String.intercalate "," (ns.map toString)

private structure Interval where
  first : Nat
  last : Nat
  data : String

private def appendInterval (rows : Array Interval) (row : Interval) : Array Interval :=
  match rows.back? with
  | some prev =>
    if prev.last + 1 == row.first && prev.data == row.data then
      rows.pop.push { prev with last := row.last }
    else
      rows.push row
  | none => rows.push row

private structure Tables where
  intervals : Array Interval
  combining : Std.HashMap Nat Nat
  decomposition : Std.TreeMap Nat (Nat × Nat)

private def properties (dir : FilePath) : IO Properties := do
  let core ← records dir "DerivedCoreProperties"
  return {
    start := ← property core "XID_Start"
    continuation := ← property core "XID_Continue"
    upper := ← property core "Uppercase"
    lower := ← property core "Lowercase"
    excluded := ← property (← records dir "DerivedNormalizationProps") "Full_Composition_Exclusion"
  }

private def readTables (dir : FilePath) : IO Tables := do
  let p ← properties dir
  let mut special : Std.HashMap Nat (String × String) := {}
  for row in ← records dir "SpecialCasing" do
    -- Only unconditional mappings override the simple ones in UnicodeData.
    let [code, lower, _, upper, ""] := row
      | continue
    special := special.insert (← hex code) (upper, lower)

  let mut intervals : Array Interval := #[]
  let mut combining := {}
  let mut decomposition := {}
  let mut first := none
  for line in ← IO.FS.lines (dir / "UnicodeData.txt") do
    let [code, name, category, cc, _, parts, _, _, _, _, _, _, upper, lower, _] := line.splitOn ";"
      | throw <| IO.userError s!"Invalid UnicodeData record: {line}"
    let c ← hex code
    -- UnicodeData represents large uniform ranges with two endpoint records.
    unless first.isSome == name.endsWith ", Last>" do
      throw <| IO.userError s!"Unpaired UnicodeData range at {code}"
    if name.endsWith ", First>" then
      first := some c
      continue
    let start := first.getD c
    first := none
    let (upper, lower) := special.getD c (upper, lower)
    let lower ← mapping c lower
    let some k := kind p c category
      | do
        -- Request names still need an initial lowercase mapping for non-identifiers.
        if lower != "0" then intervals := intervals.push ⟨c, c, s!"X 0 0 {lower}"⟩
        continue
    let data := s!"{k} {cc} {← mapping c upper} {lower}"
    intervals := appendInterval intervals ⟨start, c, data⟩
    if cc != "0" then
      let some value := cc.toNat?
        | throw <| IO.userError s!"Invalid combining class at {code}"
      combining := combining.insert c value
    -- Hangul is handled algorithmically by the readers. Ignore compatibility mappings.
    if let [a, b] := parts.splitOn " " then
      if ! a.startsWith "<" then decomposition := decomposition.insert c (← hex a, ← hex b)
  if first.isSome || intervals.isEmpty || decomposition.isEmpty then
    throw <| IO.userError "Incomplete UnicodeData.txt"
  return { intervals, combining, decomposition }

-- A mark can also change an already composed letter. For example, a dot below
-- sorts before the acute in Á and composes with the A. Equal classes block it.
private def compositions (t : Tables) : IO String := do
  let mut direct : Std.TreeMap Nat (Std.TreeSet Nat) := {}
  for (c, (a, b)) in t.decomposition do
    direct := direct.alter a fun marks => some ((marks.getD {}).insert b)
    direct := direct.insertIfNew c {}
  let mut lines := #[]
  for (c, marks) in direct do
    let mut bad := marks
    let mut base := c
    while let some (a, b) := t.decomposition.get? base do
      let limit := t.combining.getD b 0
      for mark in direct.getD a {} do
        let cc := t.combining.getD mark 0
        if 0 < cc && cc < limit then bad := bad.insert mark
      base := a
    if !bad.isEmpty then
      lines := lines.push (String.intercalate " " ((c :: bad.toList).map toString) ++ "\n")
  return String.join lines.toList

def main (args : List String) : IO Unit := do
  let dir :: flags := args
    | throw <| IO.userError "Expected the Unicode 15.1.0 database directory"
  unless flags == [] || flags == ["--write"] do
    throw <| IO.userError "Usage: lean --run tools/IdentifierData.lean <directory> [--write]"
  let tables ← readTables dir
  let ids :=
    String.join (tables.intervals.toList.map fun row => s!"{row.first} {row.last} {row.data}\n")
  for (file, contents) in [("identifiers.txt", ids), ("compositions.txt", ← compositions tables)] do
    let path := FilePath.mk "unicode" / file
    if flags == ["--write"] then
      IO.FS.writeBinFile path contents.toUTF8
      IO.println s!"Wrote {file}"
    else
      unless (← IO.FS.readBinFile path) == contents.toUTF8 do
        throw <| IO.userError s!"{file} differs from Unicode 15.1.0"
      IO.println s!"Verified {file}"
