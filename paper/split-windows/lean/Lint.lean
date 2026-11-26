import SplitWindows
import SplitWindows.Manuscript
import Batteries.Tactic.Lint
import Mathlib.Tactic.Linter.TextBased

/-!
# Lint

Runs Batteries' environment linters over every declaration of the development, the default set and
`docBlameThm`, so that every definition and every theorem carries a docstring, and mathlib's
text-based linters over every module. `scripts/verify.sh` runs this file and fails on any finding;
mathlib's syntax linters run in the build, enabled in `lakefile.toml`.
-/

#lint in SplitWindows

open Lean Elab Command Batteries.Tactic.Lint in
run_cmd do
  -- `deriving DecidableEq` on an enumeration adds `ofNat_ctorIdx`, which has no source to document
  let decls := (← liftCoreM (getDeclsInPackage `SplitWindows)).filter
    fun name ↦ !(name matches .str _ "ofNat_ctorIdx")
  let linter ← liftCoreM (getLinter `docBlameThm ``docBlameThm)
  let results ← liftCoreM (lintCore decls #[linter])
  let report ← liftCoreM (formatLinterResults results decls true "in SplitWindows" true .medium 1)
  if results.any (!·.2.isEmpty) then logError report else logInfo report

open Lean Elab Command Mathlib.Linter.TextBased in
run_cmd do
  let modules := (← getEnv).header.moduleNames.filter (`SplitWindows).isPrefixOf
  let options ← Lean.Linter.getLinterOptions
  let files ← liftIO <| lintModules options #[] modules .humanReadable false
  if files > 0 then logError m!"text: style errors in {files} of {modules.size} modules"
  else logInfo m!"text: {modules.size} modules, no style error"
