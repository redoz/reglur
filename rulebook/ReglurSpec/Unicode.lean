import Lean

namespace ReglurSpec.Unicode

-- Unicode 15.1. The source of both tables is tools/identifier_data.py.
private structure Span where
  first : Nat
  last : Nat
  kind : String := ""
  combining : Nat := 0
  upper : String := "0"
  lower : String := "0"
deriving Inhabited

private def rows (s : String) : List (List String) :=
  (s.trimAscii.toString.splitOn "\n").map fun line => line.trimAscii.toString.splitOn " "

private def spans : Array Span :=
  (rows (include_str "../../unicode/identifiers.txt")).toArray.map fun
    | [a,b,k,cc,u,l] => ⟨a.toNat!, b.toNat!, k, cc.toNat!, u, l⟩
    | _ => panic! "invalid identifier table"

private def compositions : Std.HashMap Nat (List Nat) :=
  (rows (include_str "../../unicode/compositions.txt")).foldl (fun map row =>
    map.insert row.head!.toNat! (row.tail.map String.toNat!)) {}

private def lookup (c : Char) : Span :=
  (spans.binSearch {first := c.toNat, last := c.toNat} (fun x y => x.last < y.first)).getD default

private def mapped (c : Char) (code : String) : List Char :=
  match code.splitOn "," with
  | [delta] => [Char.ofNat (Int.ofNat c.toNat + delta.toInt!).toNat]
  | values => values.map fun v => Char.ofNat v.toNat!

def capitalize (word : String) : String :=
  match word.toList with
  | [] => ""
  | c :: rest => String.ofList (mapped c (lookup c).upper ++ rest)

def lowerInitial (word : String) : String :=
  match word.toList with
  | [] => ""
  | c :: rest => String.ofList (mapped c (lookup c).lower ++ rest)

def snake (previous : String) : List Char → List Char
  | [] => []
  | c :: rest =>
    let row := lookup c
    let boundary := previous == "L" || previous == "D" ||
      (previous == "U" && rest.head?.any fun next => (lookup next).kind == "L")
    let tail := mapped c row.lower ++ snake row.kind rest
    if row.kind == "U" && boundary then '_' :: tail else tail

private def composes (a b : Nat) : Bool :=
  (0x1100 ≤ a && a ≤ 0x1112 && 0x1161 ≤ b && b ≤ 0x1175) ||
  (0xac00 ≤ a && a ≤ 0xd7a3 && (a - 0xac00) % 28 == 0 && 0x11a8 ≤ b && b ≤ 0x11c2) ||
  (compositions.get? a).any (·.contains b)

def valid (name : String) (bmpOnly : Bool) : Bool := Id.run do
  let mut starter := 0
  let mut previous := 0
  for c in name.toList do
    let row := lookup c
    if row.kind.isEmpty || row.kind == "X" || (bmpOnly && c.toNat > 0xffff) then return false
    if starter == 0 && (row.kind == "M" || row.kind == "D") then return false
    if row.combining != 0 && previous > row.combining then return false
    if (previous == 0 || previous < row.combining) && composes starter c.toNat then return false
    if row.combining == 0 then starter := c.toNat
    previous := row.combining
  return !name.isEmpty

end ReglurSpec.Unicode
