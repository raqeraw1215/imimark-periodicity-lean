import Lean.Replay
import Lean.Util.Path
import Lean.Util.Sorry

/-!
Read the local oleans as data and submit their declarations together to the
Lean kernel. The imported external libraries form the trusted base. This is
a fresh run of the same kernel as the build, not a different proof checker.
-/

open Lean

private def modules : Array Name :=
  #[`Misere.Game, `Misere.Columns, `Misere.Core, `Misere.Transitions,
    `Misere.Dynamics, `Misere.Orbits, `Misere.Stability, `Misere.Period,
    `Misere.Minimality, `Misere.Certificate, `Misere.Powers, `Misere.Times,
    `Misere.Onset, `Misere.TwiceOdd, `Misere.TwiceOddOnset, `Misere,
    `Misere.Finite, `Misere.Table2]

private def endpoints : Array Name :=
  #[`Misere.game_spec, `Misere.eventual_periodicity, `Misere.effective_period,
    `Misere.least_eventual_period, `Misere.eventual_period_iff,
    `Misere.window_iff, `Misere.exact_window_iff, `Misere.unique_onset,
    `Misere.power_two_onset, `Misere.Params.onset_iff, `Misere.twice_odd_log,
    `Misere.twice_odd_onset, `Misere.onset_lower_bound,
    `Misere.Table.test_sound, `Misere.Table.row_04, `Misere.Table.row_28]

private def ensureSafe (ci : ConstantInfo) : IO Unit := do
  if ci.isUnsafe || ci.isPartial || ci matches .axiomInfo _ then
    throw (IO.userError s!"Unsupported declaration {ci.name}")
  if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
    throw (IO.userError s!"Proof placeholder in {ci.name}")

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut externals : Array Import := #[]
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  let mut duplicates := 0
  for m in modules do
    let (md, _) ← readModuleData (← findOLean m)
    if md.isModule || md.constants.isEmpty then
      throw (IO.userError s!"Unexpected module data for {m}")
    for imp in md.imports do
      if (`Misere).isPrefixOf imp.module then
        unless modules.contains imp.module do
          throw (IO.userError s!"Missing project module {imp.module}")
      else if !externals.contains imp then
        externals := externals.push imp
    for ci in md.constants do
      -- Only these compiler-generated partial runtime implementations may
      -- be skipped. The full logical definitions and all proofs are replayed
      -- without the runtime implementations in the environment.
      let runtimeNames := #[`Misere.L._unsafe_rec, `Misere.Table.diff._unsafe_rec,
        `Misere.Table.valid._unsafe_rec]
      if runtimeNames.contains ci.name && ci.isPartial then
        IO.println s!"Omitted generated evaluator {ci.name} (unsafe={ci.isUnsafe}, partial={ci.isPartial})."
        continue
      ensureSafe ci
      match declarations[ci.name]? with
      | none => declarations := declarations.insert ci.name ci
      | some (.thmInfo old) =>
        let .thmInfo t := ci | throw (IO.userError s!"Name collision at {ci.name}")
        unless old == t do throw (IO.userError s!"Conflicting proofs at {ci.name}")
        duplicates := duplicates + 1
      | some _ => throw (IO.userError s!"Duplicate declaration {ci.name}")
    IO.println s!"Read {m} ({md.constants.size} declarations)"
  let env ← importModules externals {} (trustLevel := 0)
  for name in env.header.moduleNames do
    if (`Misere).isPrefixOf name then throw (IO.userError s!"Project dependency in base {name}")
  for (name, _) in declarations do
    if (env.find? name).isSome then throw (IO.userError s!"Base collision at {name}")
  IO.println s!"Lean {Lean.versionString}, external base only, trust level {env.header.trustLevel}"
  IO.println s!"Merged {duplicates} identical theorem copies."
  let checked ← env.replay declarations
  for (name, ci) in declarations do
    let some actual := checked.find? name | throw (IO.userError s!"Lost {name}")
    unless actual.type == ci.type do throw (IO.userError s!"Type mismatch for {name}")
  for name in endpoints do
    let some (.thmInfo _) := checked.find? name | throw (IO.userError s!"Missing theorem {name}")
    IO.println s!"Confirmed {name}"
  IO.println s!"Kernel replay passed for {declarations.size} declarations in {modules.size} project modules."
