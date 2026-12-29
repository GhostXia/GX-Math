"""Exhaustively verify budgeted reachability duality, rank-descent step tightness,
arithmetic regressions (94, 128, 6142), and the non-arithmetic L-erdos-p583 locked-cycle model."""
from collections import deque
from itertools import product
from runpy import run_path
from pathlib import Path
import heapq

here = Path(__file__).resolve().parent
pc = run_path(str(here / "check_parity_cycles.py"))
factors = pc["factors"]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    return factors(n) == [n]


def psi_n(N: int, p: int) -> int:
    return max(factors(N - p))


def unbudgeted_reachable(n_states, edges, init, goal):
    adj = {i: [] for i in range(n_states)}
    for u, v in edges:
        adj[u].append(v)
    seen = set(init)
    q = deque(init)
    while q:
        u = q.popleft()
        if u in goal:
            return True, seen
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                q.append(v)
    return False, seen


def budgeted_reachable(n_states, edges_cost, init, goal, B):
    adj = {i: [] for i in range(n_states)}
    for u, v, c in edges_cost:
        adj[u].append((v, c))
    best = {}
    pq = []
    for u in init:
        best[u] = 0
        heapq.heappush(pq, (0, 0, u))
    while pq:
        cost, steps, u = heapq.heappop(pq)
        if cost > best.get(u, B + 1):
            continue
        if u in goal and cost <= B:
            return True, cost, steps, set()
        for v, c in adj[u]:
            nc = cost + c
            if nc <= B and nc < best.get(v, B + 1):
                best[v] = nc
                heapq.heappush(pq, (nc, steps + 1, v))
    # Build exact BClosed witness on (state, rem) reachable from (init, B)
    closed = {(u, B) for u in init}
    q = deque(closed)
    while q:
        u, rem = q.popleft()
        assert u not in goal
        for v, c in adj[u]:
            if c <= rem and (v, rem - c) not in closed:
                closed.add((v, rem - c))
                q.append((v, rem - c))
    return False, None, None, closed


def verify_bclosed(edges_cost, init, goal, B, C):
    for u in init:
        assert (u, B) in C
    for u, rem in C:
        assert u not in goal
    adj = {}
    for u, v, c in edges_cost:
        adj.setdefault(u, []).append((v, c))
    for u, rem in C:
        for v, c in adj.get(u, []):
            if c <= rem:
                assert (v, rem - c) in C


def check_small_duality():
    # Exhaustively test 3-state graphs with fixed directed edges and costs in {0, 1}
    # (2^6 = 64 graphs * 3^3? Even simpler: all 3-state graphs on 6 off-diagonal pairs = 3^6 = 729!)
    pairs = [(i, j) for i in range(3) for j in range(3) if i != j]
    checked = 0
    for assignment in product([None, 0, 1], repeat=len(pairs)):
        edges_cost = [(u, v, c) for (u, v), c in zip(pairs, assignment) if c is not None]
        edges = [(u, v) for u, v, _ in edges_cost]
        unb, seen = unbudgeted_reachable(3, edges, {0}, {2})
        if not unb:
            assert 2 not in seen
            for u, v in edges:
                if u in seen:
                    assert v in seen
        for B in (0, 1, 2):
            ok, cost, steps, C = budgeted_reachable(3, edges_cost, {0}, {2}, B)
            if ok:
                assert unb and cost <= B
            else:
                verify_bclosed(edges_cost, {0}, {2}, B, C)
            checked += 1
    # Check empty init, zero-cost cycle, default cycle with exit
    ok, _, _, C = budgeted_reachable(3, [(0, 1, 0), (1, 0, 0)], set(), {2}, 5)
    assert not ok and C == set()
    ok, _, _, C = budgeted_reachable(3, [(0, 1, 0), (1, 0, 0)], {0}, {2}, 5)
    assert not ok and (0, 5) in C and (1, 5) in C
    ok0, _, _, C0 = budgeted_reachable(3, [(0, 1, 0), (1, 0, 0), (1, 2, 1)], {0}, {2}, 0)
    ok1, c1, s1, _ = budgeted_reachable(3, [(0, 1, 0), (1, 0, 0), (1, 2, 1)], {0}, {2}, 1)
    assert not ok0 and C0 == {(0, 0), (1, 0)}
    assert ok1 and c1 == 1 and s1 == 2
    print(f"Verified {checked} budgeted 3-state duality instances + boundary cases.")


def check_step_bound_tightness():
    # For every (h, L) in {0..4} x {0..4}, build the worst-case chain of h+1 segments of L default steps
    for h in range(5):
        for L in range(5):
            # states: (seg, pos) with seg in {0..h}, pos in {0..L}, plus done=(h, L)
            goal = (h, L)
            steps = 0
            interventions = 0
            seg, pos = 0, 0
            while (seg, pos) != goal:
                if pos < L:
                    pos += 1
                    steps += 1
                else:
                    seg += 1
                    pos = 0
                    interventions += 1
                    steps += 1
            assert interventions == h
            assert steps == (h + 1) * L + h
    print("Verified exact tightness of (h + 1) * L + h for all (h, L) in {0..4}^2.")


def check_arithmetic_regressions():
    # 94: min switches = 2, route 3 -s-> 7 -d-> 29 -s-> 5 (hit: 89 prime), 3 steps
    assert psi_n(94, 3) == 13 and 7 in factors(94 - 3)
    assert psi_n(94, 7) == 29
    assert psi_n(94, 29) == 13 and 5 in factors(94 - 29)
    assert is_prime(94 - 5)

    # 128: core128 closed under crnEdge and all complements composite
    core128 = [3, 5, 7, 11, 13, 23, 29, 41]
    for p in core128:
        assert is_prime(p)
        assert not is_prime(128 - p)
        assert set(factors(128 - p)) <= set(core128)

    # 6142: closed6142 closed under both default psiN and all switch edges
    closed6142 = pc["closed6142"]
    pc["check_closed"](6142, closed6142, closed6142)
    for p in closed6142:
        assert psi_n(6142, p) in closed6142

    # 6142 from 23: default 2 steps (23 -> 211 -> 659, hit 5483) vs 1 switch 1 step (23 -> 29, hit 6113)
    assert psi_n(6142, 23) == 211 and not is_prime(6142 - 211)
    assert psi_n(6142, 211) == 659 and is_prime(6142 - 659)
    assert 29 in factors(6142 - 23) and is_prime(6142 - 29)
    print("Verified arithmetic regressions for N=94, N=128, and N=6142.")


def check_p583_locked_cycle_model():
    states = ["l2a", "l2b", "l2c", "l1a", "l1b", "l1c", "pre0", "pre1", "done", "trapped"]
    idx = {s: i for i, s in enumerate(states)}
    dflt = {
        "l2a": "l2b", "l2b": "l2c", "l2c": "l2a",
        "l1a": "l1b", "l1b": "l1c", "l1c": "l1a",
        "pre0": "pre1", "pre1": "done", "done": "done",
        "trapped": "trapped",
    }
    switches = [("l2c", "l1a"), ("l1c", "pre0")]
    edges_cost = [(idx[u], idx[v], 0) for u, v in dflt.items()]
    edges_cost += [(idx[u], idx[v], 1) for u, v in switches]
    ok1, _, _, C1 = budgeted_reachable(len(states), edges_cost, {idx["l2a"]}, {idx["done"]}, 1)
    ok2, c2, s2, _ = budgeted_reachable(len(states), edges_cost, {idx["l2a"]}, {idx["done"]}, 2)
    assert not ok1
    verify_bclosed(edges_cost, {idx["l2a"]}, {idx["done"]}, 1, C1)
    assert ok2 and c2 == 2 and s2 == 8
    ok_trap, _, _, Ct = budgeted_reachable(len(states), edges_cost, {idx["trapped"]}, {idx["done"]}, 5)
    assert not ok_trap and Ct == {(idx["trapped"], 5)}
    print("Verified non-arithmetic L-erdos-p583 locked-cycle model (B=1 blocked, B=2 sharp at 8 steps).")


def check_budget_flips_choice():
    edges_cost = [(0, 1, 0), (1, 0, 0), (1, 2, 1)]
    def S_B(B, w, a):
        goal = {2} if w == a else {0}
        return budgeted_reachable(3, edges_cost, {0}, goal, B)[0]
    common_0 = [a for a in (0, 1) if all(S_B(0, w, a) for w in (0, 1))]
    common_1 = [a for a in (0, 1) if all(S_B(1, w, a) for w in (0, 1))]
    assert common_0 == [] and common_1 == [0, 1]
    print("Verified budget B=0 -> B=1 flips common action existence under fixed observation.")


if __name__ == "__main__":
    check_small_duality()
    check_step_bound_tightness()
    check_arithmetic_regressions()
    check_p583_locked_cycle_model()
    check_budget_flips_choice()
