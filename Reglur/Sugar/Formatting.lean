import Lean.Fmt
import Reglur.Sugar.Scenarios
import Reglur.Sugar.Catalog

/-!
Scenario definitions and `together do` use Lean's ordinary declaration and `do`
formatters. Only the attributes and the `expect` step introduce new syntax.
-/

namespace Reglur.Sugar

open Lean Fmt

@[fmt Reglur.Sugar.scenario]
def fmtScenario : Fmt := fun
  | `(attr| scenario%$keyword) => fmt keyword
  | `(attr| scenario%$keyword $title:str) => do
    return Layouts.spacedAtomic #[← fmt keyword, ← fmtRaw false title]
  | _ => throw .partialFormatter

@[fmt Reglur.Sugar.illustrates]
def fmtIllustrates : Fmt := fun
  | `(attr| illustrates%$keyword [%$left $ids:ident,* ]%$right) => do
    return Layouts.keywordPrefixedCollection (← fmt keyword) (← fmt left) (← fmtTSepArray ids)
      (← fmt right)
  | _ => throw .partialFormatter

@[fmt Reglur.Sugar.expectStep]
def fmtExpect : Fmt := fun
  | `(doElem| expect%$keyword $condition:term) => do
    return Layouts.keywordPrefixedTerm (← fmt keyword) (← fmt condition)
  | _ => throw .partialFormatter

end Reglur.Sugar
