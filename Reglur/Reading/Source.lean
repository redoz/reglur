import Reglur.Definition
import Std.Http.Data.URI

namespace Reglur
open Lean

private def encodePath (path : String) : String :=
  String.intercalate "/"
    ((path.splitOn "/").map fun part => toString (Std.Http.URI.EncodedSegment.encode part))

/-- Encode each component of the file path for use in a URL. -/
def SourceLocation.encodedPath (source : SourceLocation) : String := encodePath source.file

/-- Link the declaration to GitHub. Use a commit ID to pin the source lines. -/
def SourceLocation.github (source : SourceLocation) (repository revision : String) (directory := "")
    : String :=
  let base := if directory.isEmpty then "" else encodePath directory ++ "/"
  let last := if source.firstLine == source.lastLine then "" else s!"-L{source.lastLine}"
  s!"https://github.com/{repository}/blob/{revision}/{base}{source.encodedPath}#L{source.firstLine}\
    {last}"

/-- Resolve the author's link once for both editions, only for original source. -/
def Reading.linkSource (resolve : SourceLocation → Option String) (item : Json)
    : Except String Json := do
  let view := item.getObjValD "sourceView"
  if view.isNull then return item
  let name ← item.getObjValAs? String "handler" <|> item.getObjValAs? String "id"
  let first ← view.getObjValAs? Nat "firstLine"
  let code ← view.getObjValAs? String "statement"
  let source : SourceLocation := {
    declaration := name.toName
    file := ← view.getObjValAs? String "file"
    firstLine := first
    lastLine := first + (code.splitOn "\n").length - 1
  }
  let some url := resolve source
    | return item
  unless (Std.Http.URI.parse? url).any
      (fun uri => uri.scheme.val ∈ ["http", "https"] && uri.authority.any (·.userInfo.isNone)) do
    throw s!"{name}: sourceLink must return an HTTP or HTTPS URL without credentials"
  return item.setObjVal! "sourceView" (view.setObjVal! "url" (.str url))

end Reglur
