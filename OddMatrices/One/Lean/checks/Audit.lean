import Return
import Lean
open Lean
def expected : Array Name := #[`Original,`FiniteHall,`Switch,`Main,`Bridge,`Fibres,`OddPart,`Adjust,`Return]
def project (n : Name) := expected.contains n
set_option maxHeartbeats 16000000
set_option pp.funBinderTypes true
#eval IO.println "BEGIN TYPES"
#print Simultaneous.HasBoth
#print Joint.Expansion
#print Joint.touch
#print Joint.Odd
#print Joint.pt
#print Joint.both
#print Joint.DataOK
#print Joint.solves
#print Joint.edges
#print Reserve.Tests
#print Reserve.Budget
#print Reserve.Outer
#print Reserve.fibre
#print OddPart.roots
#print OddPart.paired
#print Adjust.margin
#print Adjust.cell
#print Adjust.build
#print Return.lineMat
#print Return.wedge
#check Return.question
#print axioms Return.question
#check Return.noNeg
#print axioms Return.noNeg
#check Return.adjLine
#print axioms Return.adjLine
#check Return.rankProduct
#print axioms Return.rankProduct
#check Return.rankSum
#print axioms Return.rankSum
#check Return.rankDirections
#print axioms Return.rankDirections
#check OddPart.rootsOdd
#print axioms OddPart.rootsOdd
#check OddPart.companion
#print axioms OddPart.companion
#check OddPart.symmetricEdges
#print axioms OddPart.symmetricEdges
#check OddPart.fixedProduct
#print axioms OddPart.fixedProduct
#check OddPart.fixedSum
#print axioms OddPart.fixedSum
#check OddPart.extend
#print axioms OddPart.extend
#check OddPart.original
#print axioms OddPart.original
#check Adjust.margin_cell
#print axioms Adjust.margin_cell
#check Adjust.path_value
#print axioms Adjust.path_value
#check Adjust.correction_value
#print axioms Adjust.correction_value
#check Adjust.build_value
#print axioms Adjust.build_value
#check Adjust.realize
#print axioms Adjust.realize
#check Adjust.realize_classes
#print axioms Adjust.realize_classes
#check Joint.cycle
#print axioms Joint.cycle
#check Joint.transversal
#print axioms Joint.transversal
#check Joint.complete
#print axioms Joint.complete
#check Reserve.prodFibre
#print axioms Reserve.prodFibre
#check Reserve.sumFibre
#print axioms Reserve.sumFibre
#check Reserve.localBound
#print axioms Reserve.localBound
#check Reserve.survive
#print axioms Reserve.survive
#check Reserve.thresholds
#print axioms Reserve.thresholds
#check Reserve.dataFrom
#print axioms Reserve.dataFrom
#eval IO.println "END TYPES"
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    unless project m do IO.println s!"DRIVER {m}"
  let mut decls : Std.HashSet Name := {}
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if project moduleName then
      for ci in info.constants do
        let deps ← collectAxioms ci.name
        for ax in deps do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "Unapproved axiom {ax} at {ci.name}"
        IO.println s!"PROJECT_AX {moduleName} {ci.name} {deps.toList}"
        if let .thmInfo _ := ci then
          IO.println s!"PROJECT_THM {moduleName} {ci.name}"
          if (`_private).isPrefixOf ci.name then
            let axs ← collectAxioms ci.name
            IO.println s!"PRIVATE_THM {moduleName} {ci.name} {axs.toList}"
      for id in info.constNames do
        IO.println s!"PROJECT_DECL {moduleName} {id}"
        decls := decls.insert id
  if decls.isEmpty then throwError "Empty library"
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"
run_cmd do
  let env ← getEnv
  let mut ns : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if project m then
      for ci in data.constants do
        ns := ns.insert ci.name
  for n in ns do
    let some ci := env.checked.get.find? n | throwError "unknown {n}"
    IO.println s!"NODE\t{n}"
    for a in ci.getUsedConstantsAsSet do
      if ns.contains a then IO.println s!"EDGE\t{n}\t{a}"



