import Erdos790JSP
import Lean.Replay
import Lean.Elab.Command

set_option maxHeartbeats 0

open Lean

private partial def addDependencies (env : Environment) (name : Name)
    (closure : Std.HashMap Name ConstantInfo) : Except String (Std.HashMap Name ConstantInfo) := do
  if closure.contains name then return closure
  let some info := env.find? name | throw s!"Missing declaration {name}"
  let mut closure := closure.insert name info
  for dependency in info.getUsedConstantsAsSet do
    closure ← addDependencies env dependency closure
  if let .inductInfo info := info then
    for member in info.all do
      closure ← addDependencies env member closure
  return closure


open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`Erdos790.matching_upper_bound, `Erdos790.matching_order, `Erdos790.korsky, `Erdos790.erdos_790_part_i, `Erdos790.erdos_790_part_ii, `Erdos790.erdos_790_exponent, `Erdos790.erdos_790, `Erdos790.eventually_rpow_le_l, `Erdos790JSP.safe_iff, `Erdos790JSP.guaranteed_iff, `Erdos790JSP.extremal_eq, `Erdos790JSP.matching_order, `Erdos790JSP.upper_bound, `Erdos790JSP.lower_bound, `Erdos790JSP.first_question, `Erdos790JSP.second_question, `Erdos790JSP.exponent, `OAI.Erdos3.manuscriptQuantitativeDensityTheorem]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut closure : Std.HashMap Name ConstantInfo := {}
  for name in targets do
    let some (.thmInfo _) := env.find? name | throwError "Missing theorem {name}"
    match addDependencies env name closure with
    | .ok found => closure := found
    | .error message => throwError message
  for (name, info) in closure do
    if let .axiomInfo _ := info then
      if !allowed.contains name then throwError "Unexpected axiom {name}"
  let fresh ← liftIO mkEmptyEnvironment
  let kernel ← liftIO <| fresh.toKernelEnv.replay closure
  let mut replayed : Nat := 0
  for (name, info) in closure do
    if let .thmInfo _ := info then
      let some (.thmInfo _) := kernel.find? name | throwError "Kernel did not replay {name}"
      replayed := replayed + 1
  logInfo m!"Fresh kernel accepted all {targets.size} submitted audit targets and {replayed} total theorems in their referenced closure ({closure.size} declarations). No unexpected axioms."
