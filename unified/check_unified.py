"""Build local imports in dependency order and audit axioms and proof coverage."""
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess

root = Path(__file__).resolve().parent
sources = {p.relative_to(root).with_suffix("").as_posix().replace("/", "."): p
           for p in [*root.glob("*.lean"), *(root / "fusion").glob("*.lean")]}
order = TopologicalSorter()
for name, path in sources.items():
    imports = (line.split()[1] for line in path.read_text(encoding="utf-8-sig").splitlines()
               if line.startswith("import "))
    order.add(name, *(dep for dep in imports if dep in sources))
order.prepare()
lean = [os.environ.get("LEAN", "lean"), "-j2", "-R", str(root)]

with TemporaryDirectory(dir=root) as directory:
    env = dict(os.environ, LEAN_PATH=directory)

    def build(path):
        target = Path(directory, path.relative_to(root)).with_suffix(".olean")
        target.parent.mkdir(exist_ok=True)
        result = subprocess.run([*lean, "-o", target, path], env=env, stdout=subprocess.PIPE)
        if result.returncode or b"warning:" in result.stdout:
            print(result.stdout.decode("utf-8"))
        result.check_returncode()

    modules = []
    with ThreadPoolExecutor(max_workers=4) as pool:
        while order.is_active():
            batch = sorted(order.get_ready(), key=lambda m: -sources[m].stat().st_size)
            list(pool.map(build, (sources[m] for m in batch)))
            modules.extend(batch)
            order.done(*batch)

    audit = Path(directory, "Audit.lean")
    audit.write_text("import Lean\n" + "".join(f"import {m}\n" for m in modules)
                     + "private def modules : Array Lean.Name := #["
                     + ", ".join(f"`{m}" for m in modules) + "]\n" + """
open Lean
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut ts : Nat := 0
  let mut axiomFree : Nat := 0
  let mut used : Array Name := #[]
  let mut seen : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let m := env.header.moduleNames[idx.toNat]!
    if !(modules.contains m) then continue
    if !seen.contains m then seen := seen.push m
    n := n + 1
    let ax ← Lean.collectAxioms name
    if info.isTheorem then
      ts := ts + 1
      if ax.isEmpty then axiomFree := axiomFree + 1
    for a in ax do
      if !used.contains a then used := used.push a
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "unexpected dependency {name} {a}"
  unless seen.size == modules.size do throwError "missing modules {seen.size}"
  logInfo m!"modules {seen.size}, constants {n}, theorem entries {ts}, without axioms {axiomFree}, axioms {used}"
  -- Only count local constants actually referenced by a statement or proof.
  for root in [`Unified.unified_master, `Unified.Example6142.sharp, `CyclicFactorTest.blind,
      `Unified.Choice.failure_iff, `Unified.Choice.hitting_iff, `Unified.Choice.noisy_iff,
      `Unified.Choice.query_bound, `Unified.Choice.Ports.bank_iff,
      `Unified.Choice.Rows6142.realized, `Unified.Choice.Rows6142.legal,
      `Unified.Choice.Rows6142.sharp,
      `Unified.Reachability.reach_iff_closed,
      `Unified.Reachability.breach_iff_bclosed,
      `Unified.Reachability.ranked_descent_bound,
      `Unified.Reachability.intervention_floor,
      `Unified.Reachability.closed_refutes_descent,
      `Unified.Reachability.Examples.finiteSwitching_reachable_iff_corollary,
      `Unified.Reachability.Examples.unified_closure_duality_graph_core,
      `Unified.Reachability.Examples.finiteSwitching_ranked_switching_with_steps,
      `Unified.Reachability.Examples.exact_two_at_94_via_reachability,
      `Unified.Reachability.Examples.descent_fails_on_6142,
      `Unified.Reachability.Examples.all_rebuilds_blocked_at_128,
      `Unified.Reachability.Examples.budget_flips_common_choice,
      `Unified.Reachability.Examples.p583_ranked_bound,
      `Unified.Reachability.Examples.p583_bound_sharp,
      `Unified.Reachability.Examples.p583_budget_one_blocked,
      `Unified.Reachability.Examples.p583_trapped_refutes_descent,
      `Unified.SignedEnergy.signed_separation_from_robust,
      `Unified.SignedEnergy.signed_upper_separation,
      `Unified.SignedEnergy.signed_separation_tight_boundary,
      `Unified.SignedEnergy.constant_kernel_annihilated,
      `Unified.SignedEnergy.robust_separates_worlds,
      `Unified.SignedEnergy.local_pos_of_leakage_bound,
      `Unified.SignedEnergy.scaled_local_pos_of_leakage_bound,
      `Unified.SignedEnergy.exists_local_witness_of_sum_pos,
      `Unified.SignedEnergy.robust_signed_to_local_witness,
      `Unified.SignedEnergy.Examples.pos_dual_error_example,
      `Unified.SignedEnergy.Examples.neg_equal_energy_opposite_direction,
      `Unified.SignedEnergy.Examples.global_pos_local_zero_counterexample,
      `Unified.SignedEnergy.Examples.short_box_periodic_leakage_channel,
      `Unified.SignedEnergy.Examples.four_prechosen_scale_control,
      `Unified.SignedEnergy.Examples.dec_blind_conflict,
      `Unified.SignedEnergy.Examples.dec_chain_eliminates_conflict,
      `Unified.SignedEnergy.Examples.p583_signed_pricing_violation,
      `Unified.SignedEnergy.Examples.p375_local_prime_bucket_witness,
      `Unified.Transfer.lift_breach,
      `Unified.Transfer.lift_reach,
      `Unified.Transfer.sim_breach,
      `Unified.Transfer.pullback_closed,
      `Unified.Transfer.transfer_breach_impossibility,
      `Unified.Transfer.pullback_bclosed,
      `Unified.Transfer.transfer_dynRoute,
      `Unified.Transfer.transfer_ranked_descent,
      `Unified.Transfer.transfer_common_choice,
      `Unified.Transfer.transfer_executable_policy,
      `Unified.Transfer.transfer_choice_impossibility,
      `Unified.Transfer.transfer_signed_local_witness,
      `Unified.Transfer.Examples.prod_locked_descent_transfer,
      `Unified.Transfer.Examples.tagged_cycle_lift_reuse,
      `Unified.Transfer.Examples.tagged_port_policy_transfer,
      `Unified.Transfer.Examples.arithmetic_6142_obstruction_via_sim,
      `Unified.Transfer.Examples.failure_1_projection_merges_states,
      `Unified.Transfer.Examples.failure_2_abstract_path_not_liftable,
      `Unified.Transfer.Examples.failure_3_cost_inflation,
      `Unified.Transfer.Examples.failure_4_goal_distortion,
      `Unified.Transfer.Examples.p282_modular_lift_failure,
      `Unified.Transfer.Examples.collatz_link_descent_transfer] do
    let mut todo := [root]
    let mut visited : NameSet := {}
    let mut deps : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if visited.contains name then continue
      visited := visited.insert name
      let some idx := env.getModuleIdxFor? name | continue
      let m := env.header.moduleNames[idx.toNat]!
      unless modules.contains m do continue
      deps := deps.insert m
      let some info := env.find? name | continue
      todo := info.getUsedConstantsAsSet.toList ++ todo
    if deps.isEmpty then throwError "missing theorem {root}"
    logInfo m!"{root} axioms {← Lean.collectAxioms root}"
    logInfo m!"{root} references {deps.toList.length} local modules {deps.toList}"
""", encoding="utf-8")
    subprocess.run([lean[0], audit], env=env, check=True)
