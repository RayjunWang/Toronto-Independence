import TorontoIndependence
import ConstructibleUniverse.SetTheory.ZFC.Constructible.CHRelativeConsistency
import TorontoIndependence.Topology.TorontoPowers
import TorontoIndependence.Topology.TorontoSuccessor
import TorontoIndependence.Topology.TorontoBlocks
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
No theorems are declared here. Report dependencies for every constant
in the supplied project modules, including automatically generated ones.
-/

open Lean Elab Command
set_option maxHeartbeats 50000000 in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut total : Nat := 0
  let mut thms : Nat := 0
  let whitelist := #[`propext, `Classical.choice, `Quot.sound]
  for name in env.header.moduleNames, md in env.header.moduleData do
    let key := name.toString
    if key == "TorontoIndependence" || key.startsWith "TorontoIndependence." ||
        key.startsWith "ConstructibleUniverse." then
      let mut nthm : Nat := 0
      for c in md.constants do
        if let .axiomInfo _ := c then throwError "axiom declaration {c.name}"
        if let .thmInfo _ := c then nthm := nthm + 1
        let ax ← collectAxioms c.name
        for a in ax do
          unless whitelist.contains a do
            throwError "unexpected axiom {a} in {c.name}"
      count := count + 1
      total := total + md.constants.size
      thms := thms + nthm
  unless count == 384 do throwError "Expected to audit 384 modules, found {count}"
  logInfo m!"Axiom audit complete: {count} modules, {total} constants, {thms} theorem entries"

#print axioms TorontoIndependence.cardinal_obstruction
#print axioms TorontoIndependence.discrete_of_gch
#print axioms TorontoIndependence.existence_iff
#print axioms TorontoIndependence.model_without_example
#print axioms TorontoIndependence.model_with_example
#print axioms TorontoIndependence.independence
#print axioms Crosscheck.independence
#print axioms Sets.Text.toronto_independence
