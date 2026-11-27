/-
File: translator/Lean2Agda/Main.lean
-/
import Lean2Agda
import Lean

/-!
# The shell

The translator's IO: it imports the environment, runs the pure core on
it, and writes what the core returns.  The executable's root,
`translator/Main.lean`, parses the command line and calls `run`; it is a
module of its own so that the tests, which import this one for
`importEnvironment`, can be an executable too.
-/

namespace Lean2Agda

open Lean

/-- Lake supplies LEAN_PATH.  Imported environment extensions require
initializers and interpreter support, as in the existing atlas program. -/
def importEnvironment (modules : Array Name) : IO Environment := do
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  importModules (modules.map ({ module := · })) {} (loadExts := true)

/-- The scaffold's comment names the roots, up to five. -/
def scaffoldComment (closure : Closure) : String :=
  let shown := closure.roots.toList.take 5 |>.map agdaIdent
  let more := if closure.roots.size > 5 then s!" and {closure.roots.size - 5} more" else ""
  s!"lean2agda, profile U: the scaffold of the closure of {" ".intercalate shown}{more}"

/-- Write `text` to `file`, making its directory first. -/
def writeMaking (file : System.FilePath) (text : String) : IO Unit := do
  if let some parent := file.parent then IO.FS.createDirAll parent
  IO.FS.writeFile file text

/-- The `.agda` files under `dir`, outside `_build/`, that are not in
`written`: modules an earlier run left, which a check of `dir` would
read as part of the tree. -/
def strayModules (dir : System.FilePath) (written : Array System.FilePath) :
    IO (Array System.FilePath) := do
  if !(← dir.isDir) then return #[]
  let own := written.map toString
  let found ← dir.walkDir (enter := fun p => pure (p.fileName != some "_build"))
  return found.filter fun p => p.extension == some "agda" && !own.contains (toString p)

/-- With `--out DIR`, write the listing, the names sidecars of the shared
closure (so that they cover its auxiliary definitions), the scaffold's
tree of modules, each at the path of its source module's sidecar (a part
beside it, in a directory of the module's name), the library file and a
`libraries` file naming it by its absolute path, the module importing
every module, and `refusals.txt`, one line per declaration the scaffold
refuses, with its reason.  A `DIR` holding a module this run does not
write is refused before anything is written, since a check of `DIR`
would read it as part of the tree; nothing in it is deleted.  Under
`--specialize`, `specialized` is the emitted rule's `Splits` and
instances, which `run` has already made (`specializationWith`). -/
def writeOutputs (env : Environment) (args : Args) (dir : System.FilePath) (closure : Closure)
    (listing : String) (specialized : Option (Splits × Array InstanceRecord)) : IO Unit := do
  -- With `--specialize` the scaffold and the sidecars are those of the
  -- closure of instances; the listing stays the closure's as loaded.
  let (emitted, splits) ← match specialized with
    | some (splits, instances) => do
      pure (← IO.ofExcept (instanceClosure closure splits instances), some splits)
    | none => pure (closure, none)
  let shared ← IO.ofExcept (shareClosure env args.share emitted)
  let maps ← IO.ofExcept <| moduleNameMaps args.root shared args.specialize
  let tree ← IO.ofExcept (scaffoldTree env args.root shared args.split args.arithmetic splits args.prop)
  let comment := scaffoldComment closure
  let everything := tree.everythingPath.foldl (· / ·) dir |>.addExtension "agda"
  let strays ← strayModules dir (tree.modules.map (·.filePath dir) |>.push everything)
  if h : 0 < strays.size then
    let more := if strays.size > 1 then s!" and {strays.size - 1} more" else ""
    throw <| IO.userError s!"--out {dir} holds modules this closure does not emit ({strays[0]}{more}); remove them or choose another directory"
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "closure.txt") listing
  for map in maps do
    writeMaking (map.sidecarPath dir) map.render
  for m in tree.modules do
    writeMaking (m.filePath dir) (m.render comment tree.options)
  writeMaking everything (tree.renderEverything comment)
  IO.FS.writeFile (dir / tree.libraryFile) (tree.renderLibrary comment)
  IO.FS.writeFile (dir / "libraries") s!"{← IO.FS.realPath (dir / tree.libraryFile)}\n"
  IO.FS.writeFile (dir / "refusals.txt") tree.renderRefusals

def run (args : Args) : IO Unit := do
  let env ← importEnvironment args.modules
  let roots ← IO.ofExcept (selectRoots env args.modules args.declarations)
  let closure ← IO.ofExcept (dependencyClosure env roots)
  let listing := renderClosure args.profile closure
  -- Under `--specialize`, the closure's sites (most of the time, in the
  -- kernel's inference at projections) and the emitted rule's analysis
  -- are made once: `--out` emits its instances, and `--stats` counts
  -- them and the other rule's from the same sites.
  let sites ← if args.specialize && (args.out.isSome || args.stats) then
      some <$> IO.ofExcept (closureSites env closure)
    else pure none
  let emitted ← sites.mapM fun s => IO.ofExcept (specializationWith env defaultSplitRule closure s)
  if let some dir := args.out then
    writeOutputs env args dir closure listing (emitted.map fun (splits, instances, _) => (splits, instances))
  (← IO.getStdout).putStr listing
  if args.stats then (← IO.getStdout).putStr closure.stats.render
  -- The specialization's counts under each rule, the emitted one first.
  if let (true, some s, some (_, _, stats)) := (args.stats, sites, emitted) then
    (← IO.getStdout).putStr stats.render
    let (_, _, other) ← IO.ofExcept (specializationWith env defaultSplitRule.other closure s)
    (← IO.getStdout).putStr other.render

end Lean2Agda
