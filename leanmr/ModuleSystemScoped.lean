import Lean

/-!
# Scoped `module-system`

TauCetiTools' `ModuleSystem.lean` reads `ModuleData.isModule` from the compiled `.olean` of every
`TauCeti` module. This reads it for the modules listed in the file named by the first argument
(the changed modules), with the same messages and the full inventory's module count. Every other
module's source, and so its flag, is unchanged from the green merge base.
-/

open Lean

def auditedRoot : Name := `TauCeti

def pathToModule (p : System.FilePath) : Name :=
  (p.withExtension "").components.foldl (fun n s => Name.mkStr n s) Name.anonymous

partial def collectLeanModules (dir : System.FilePath) : IO (Array Name) := do
  let mut acc := #[]
  for entry in (← dir.readDir) do
    if (← entry.path.isDir) then
      acc := acc ++ (← collectLeanModules entry.path)
    else if entry.path.extension == some "lean" then
      acc := acc.push (pathToModule entry.path)
  return acc

def auditedModules : IO (Array Name) :=
  return #[auditedRoot] ++ (← collectLeanModules (auditedRoot.toString : System.FilePath))

/-- `@[noinline]` ends `modData`'s lifetime before the caller frees its mmap'd region. -/
@[noinline] def getIsModule (modData : Lean.ModuleData) : BaseIO Bool :=
  return modData.isModule

def moduleIsOptedIn (m : Name) : IO (Option Bool) := do
  let olean ← findOLean m
  if !(← olean.pathExists) then return none
  let (data, region) ← readModuleData olean
  let isModule ← getIsModule data
  unsafe region.free
  return some isModule

def main (args : List String) : IO UInt32 := do
  let [listing] := args
    | IO.eprintln "usage: lean --run ModuleSystemScoped.lean MODULE-LIST"; return 2
  initSearchPath (← findSysroot)
  let modules ← auditedModules
  let selected := (← IO.FS.lines listing).filter (!·.isEmpty) |>.map String.toName
  let mut bad : Array Name := #[]
  for m in selected do
    match ← moduleIsOptedIn m with
    | some true => pure ()
    | some false => bad := bad.push m
    | none => IO.eprintln s!"module-system: no `.olean` for {m} (did `lake build` run?)"
              bad := bad.push m
  if modules.isEmpty then
    IO.eprintln s!"module-system: found 0 modules under {auditedRoot}: the audit is miswired."
    return 1
  if bad.isEmpty then
    IO.println s!"module-system: all {modules.size} {auditedRoot} module(s) opt into the module system."
    return 0
  else
    IO.eprintln s!"module-system: {bad.size} of {modules.size} {auditedRoot} module(s) do not opt \
      into the module system (their compiled `.olean` has isModule = false):"
    for m in bad do IO.eprintln s!"  {m}"
    IO.eprintln "Add `module` as the first line of each (after the copyright header), and make \
      imports `public import` where the import's contents appear in this file's public API."
    return 1
