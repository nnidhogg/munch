#!/usr/bin/env python3
"""Write checks/statements.txt: the elaborated statement of every manuscript theorem and the definitions it reaches.

Each theorem indexed in COVERAGE.md is printed with every implicit argument, universe and full name (`pp.all`), in
the index's order, followed by the type and value of every definition, inductive type and constructor of the
development that those statements reach, sorted by name. A change to a statement, or to a definition a statement
rests on, shows in the file's diff.
"""
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
MODULE = "SplitWindows.Manuscript"
PACKAGES = ["SplitWindows", "SplitPoints"]
OUTPUT = ROOT / "checks" / "statements.txt"

PROGRAM = """\
import MODULE
open Lean Meta Elab Command
set_option pp.all true

run_cmd liftTermElabM do
  let env ← getEnv
  let render (e : Expr) : MetaM String := return (← ppExpr e).pretty 1000000
  let head (c : ConstantInfo) : MetaM String := do
    let levels := ", ".intercalate (c.levelParams.map toString)
    return s!"{c.name}.\\{{levels}} : {← render c.type}"
  let ours (n : Name) : Bool := [PACKAGES].contains n.getRoot
  let mut todo : Array Name := #[]
  for n in [NAMES] do
    let c ← getConstInfo n
    IO.println s!"theorem {← head c}"
    todo := todo ++ c.type.getUsedConstants
  let mut seen : NameSet := {}
  let mut found : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n || !ours n then continue
    seen := seen.insert n
    let some c := env.find? n | continue
    match c with
    | .thmInfo _ | .recInfo _ | .quotInfo _ | .axiomInfo _ => continue
    | _ => found := found.push n
    todo := todo ++ c.type.getUsedConstants
    match c with
    | .defnInfo d => todo := todo ++ d.value.getUsedConstants
    | .opaqueInfo d => todo := todo ++ d.value.getUsedConstants
    | .inductInfo d => todo := todo ++ d.ctors.toArray
    | _ => pure ()
  for n in found.qsort (·.toString < ·.toString) do
    let some c := env.find? n | continue
    match c with
    | .defnInfo d => IO.println s!"def {← head c} := {← render d.value}"
    | .opaqueInfo d => IO.println s!"opaque {← head c} := {← render d.value}"
    | .inductInfo _ => IO.println s!"inductive {← head c}"
    | .ctorInfo _ => IO.println s!"constructor {← head c}"
    | _ => IO.println s!"constant {← head c}"
"""


def main():
    index = (ROOT / "COVERAGE.md").read_text(encoding="utf-8")
    names = re.findall(r"^\| [^|]+ \| [^|]* \| `([^`]+)` *\|", index, re.M)
    program = (
        PROGRAM.replace("MODULE", MODULE)
        .replace("PACKAGES", ", ".join("`" + name for name in PACKAGES))
        .replace("NAMES", ", ".join(f"`{MODULE}.{name}" for name in names))
    )
    run = subprocess.run(["lake", "env", "lean", "--stdin"], input=program, capture_output=True, text=True, cwd=ROOT)
    if run.returncode != 0 or run.stderr:
        sys.exit("statements: " + (run.stderr or run.stdout)[-2000:])
    lines = run.stdout.splitlines()
    theorems = sum(line.startswith("theorem ") for line in lines)
    if theorems != len(names):
        sys.exit(f"statements: {theorems} statements printed but {len(names)} indexed")
    OUTPUT.write_text(run.stdout, encoding="utf-8")
    print(f"statements: {theorems} manuscript statements and {len(lines) - theorems} definitions recorded")


if __name__ == "__main__":
    main()
