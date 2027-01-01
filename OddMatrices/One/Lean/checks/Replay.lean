import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

open Lean

def expected : Array Name := #[`Original,`FiniteHall,`Switch,`Main,`Bridge,`Fibres,`OddPart,`Adjust,`Return]

def project (n : Name) := expected.contains n

def sameInfo : ConstantInfo → ConstantInfo → Bool
  | .defnInfo a, .defnInfo b => a == b
  | .thmInfo a, .thmInfo b => a == b
  | .opaqueInfo a, .opaqueInfo b => a == b
  | .inductInfo a, .inductInfo b =>
    a.toConstantVal == b.toConstantVal && a.numParams == b.numParams && a.numIndices == b.numIndices &&
    a.all == b.all && a.ctors == b.ctors && a.numNested == b.numNested && a.isRec == b.isRec &&
    a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b => a == b
  | .recInfo a, .recInfo b => a == b
  | _, _ => false

def allowed := #[`propext, `Classical.choice, `Quot.sound]

def audit (env : Environment) (ds : Std.HashMap Name ConstantInfo) : IO Unit := do
  let visit : CollectAxioms.M Unit := ds.toArray.forM fun p => CollectAxioms.collect p.1
  let (_, s) := (visit.run env).run {}
  for n in s.axioms do
    unless allowed.contains n do throw <| IO.userError s!"unknown axiom {n}"
  for n in s.visited.toList do
    let some c := env.checked.get.find? n | throw <| IO.userError s!"missing dependency {n}"
    if c.isUnsafe || c.isPartial then throw <| IO.userError s!"non-total dependency {n}"
  IO.println s!"AXIOMS {ds.size} declarations, {s.visited.toList.length} visited, union {s.axioms}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let source ← importModules #[{module := `Return}] {} 0
  let mut ds : Std.HashMap Name ConstantInfo := {}
  let mut deps : Array Import := #[]
  let mut found : Array Name := #[]
  let mut physical := 0
  let mut thms := 0
  for n in source.header.moduleNames, data in source.header.moduleData do
    if project n then
      if found.contains n || data.constants.isEmpty then throw <| IO.userError s!"module {n}"
      found := found.push n
      IO.println s!"MODULE {n} {data.constants.size}"
      for i in data.imports do
        if !project i.module && !deps.any (fun j => i.module == j.module) then deps := deps.push i
      for ci in data.constants do
        physical := physical + 1
        let k := ci.name
        IO.println s!"SLOT {n} {k}"
        if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"non-total {k}"
        if let .axiomInfo _ := ci then throw <| IO.userError s!"local axiom {k}"
        let some orig := source.checked.get.find? k | throw <| IO.userError s!"missing source {k}"
        unless sameInfo ci orig do throw <| IO.userError s!"source mismatch {k}"
        if let some prev := ds[k]? then
          unless sameInfo ci prev do throw <| IO.userError s!"duplicate mismatch {k}"
          IO.println s!"DUPLICATE {k}"
        else
          ds := ds.insert k ci
          if let .thmInfo _ := ci then
            thms := thms + 1
            IO.println s!"THEOREM {k}"
          else IO.println s!"DECL {k}"
    else
      IO.println s!"IMPORT {n}"
  unless expected.all found.contains do throw <| IO.userError "incomplete closure"
  IO.println s!"PHYSICAL {physical} unique {ds.size} duplicates {physical - ds.size}"
  audit source ds
  let base ← importModules deps {} 0
  for m in base.header.moduleNames do IO.println s!"BASE {m}"
  for dep in deps do IO.println s!"DIRECT {dep.module}"
  if base.header.moduleNames.any project then throw <| IO.userError "project in base"
  for (k, _) in ds do
    if base.contains k then throw <| IO.userError s!"name conflict {k}"
  -- Each original module gets its own elaborator name index. The accumulator is
  -- always the kernel environment just checked by Lean, never the source environment.
  let mut checked := base
  let mut count := 0
  for n in expected do
    let some idx := source.header.moduleNames.idxOf? n
      | throw <| IO.userError s!"missing source module {n}"
    let data := source.header.moduleData[idx]!
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      let k := ci.name
      if checked.toKernelEnv.find? k |>.isSome then
        throw <| IO.userError s!"unexpected existing declaration {k}"
      if batch.contains k then throw <| IO.userError s!"local duplicate {k}"
      batch := batch.insert k ci
    for (name, _) in batch do
      let visit : CollectAxioms.M Unit := CollectAxioms.collect name
      let (_, ax) := (visit.run source).run {}
      for c in ax.axioms do
        unless allowed.contains c do throw <| IO.userError s!"axiom {name} {c}"
      IO.println s!"AX {n} {name} {ax.axioms}"
    let step ← checked.replay batch
    checked := Environment.ofKernelEnv step.toKernelEnv
    for (k,ci) in batch do
      let some got := checked.toKernelEnv.find? k
        | throw <| IO.userError s!"missing after batch {n}: {k}"
      unless sameInfo ci got && ci.type == got.type && ci.value? (allowOpaque := true) == got.value? (allowOpaque := true) do throw <| IO.userError s!"mismatched after batch {n}: {k}"
    count := count + batch.size
    IO.println s!"BATCH {n} {batch.size}"
    (← IO.getStdout).flush
  unless count == physical && count == ds.size do
    throw <| IO.userError "replay count mismatch"
  for (k,ci) in ds do
    let some got := checked.checked.get.find? k | throw <| IO.userError s!"missing replay {k}"
    unless sameInfo ci got && ci.type == got.type && ci.value? (allowOpaque := true) == got.value? (allowOpaque := true) do throw <| IO.userError s!"replayed declaration mismatch {k}"
    IO.println s!"CHECKED {k}"
  audit checked ds
  let action : CollectAxioms.M Unit := ds.toArray.forM fun pair => CollectAxioms.collect pair.1
  let (_, u) := (action.run checked).run {}
  for a in u.axioms do IO.println s!"AXIOM {a}"
  IO.println s!"PASS modules={found.size} physical={physical} unique={ds.size} thms={thms} base={base.header.moduleNames.size}"


