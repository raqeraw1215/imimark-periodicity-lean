"""Exact onset via the finite seed and timing rules of Misere.Times and Misere.Onset."""

from __future__ import annotations

import argparse
from dataclasses import dataclass

from game import outcomes


def split(a: int) -> tuple[int, int, int]:
    if a < 2 or a % 2:
        raise ValueError("the step must be positive and even")
    d = a & -a
    return d // 2, d, a // d


def neighbor(u: int, b: int) -> int:
    return (u + (u % 2) * b) // 2


def cycles(b: int) -> list[tuple[int, ...]]:
    """The nonzero cycles, each in forward T-order."""
    seen = {0}
    result = []
    for u in range(1, b):
        if u in seen:
            continue
        v, orbit = u, []
        while v not in seen:
            orbit.append(v)
            seen.add(v)
            v = neighbor(v, b)
        if v != u or not any((w ^ neighbor(w, b)) & 1 for w in orbit):
            raise AssertionError((b, u, "bad orbit"))
        result.append(tuple(orbit))
    return result


@dataclass(frozen=True)
class Timing:
    first: int
    start: int


@dataclass(frozen=True)
class Answer:
    a: int
    onset: int
    prefix_onset: int
    phases: dict[int, int]
    times: dict[int, Timing]
    candidates: dict[int, int]

    @property
    def bound(self) -> int:
        _, d, b = split(self.a)
        return 6 * self.a * b * (1 << (b - 1)) * (d + 1)


def fill_backwards(orbit: tuple[int, ...], b: int, known: dict[int, int], rule) -> None:
    """Every maximal gap in known entries is traversed just once."""
    for u in orbit:
        gap = []
        while u not in known:
            gap.append(u)
            if len(gap) > len(orbit):
                raise AssertionError("cycle has no starting entry")
            u = neighbor(u, b)
        for w in reversed(gap):
            known[w] = rule(w, known[neighbor(w, b)])


def solve(a: int, x: bytearray | None = None) -> Answer:
    q, d, b = split(a)
    # The last required state is at row 12q+4. This also covers all comparisons
    # starting below row 6(q+1), including their 3-row translates.
    size = (12 * q + 5) * a
    if x is None:
        x = outcomes(a, size)
    if len(x) < size:
        raise ValueError("incomplete direct prefix")
    short = 6 * (q + 1) * a
    early = next((n + 1 for n in range(short - 1, -1, -1) if x[n] != x[n + 3 * a]), 0)
    phases = {0: 1 if (d.bit_length() - 1) % 2 else 2}
    times: dict[int, Timing] = {}
    candidates: dict[int, int] = {}
    for orbit in cycles(b):
        seeds = {u: x[(6 * q + 4) * a + d * u : size : 6 * a] for u in orbit}
        if any(len(s) != q + 1 for s in seeds.values()):
            raise AssertionError("seed interval has the wrong length")
        first = {u: q + s.index(1) for u, s in seeds.items() if 1 in s}
        if not first:
            phases.update({u: 0 if u % 2 else 2 for u in orbit})
            continue
        phases.update(dict.fromkeys(orbit, 1))
        fill_backwards(orbit, b, first, lambda _u, f: 2 * f + 1)
        initial = {u: q + s.rfind(b"\x00") + 1 for u, s in seeds.items()}
        start = {}
        for u in orbit:
            v = neighbor(u, b)
            if (u ^ v) & 1:
                start[u] = initial[u] if seeds[u][-1] else 2 * first[v] + 1
        fill_backwards(orbit, b, start, lambda u, m: initial[u] if m == q else 2 * m + 1)
        for u in orbit:
            times[u] = Timing(first[u], start[u])
            if start[u] > q:
                candidates[u] = (6 * start[u] + 1) * a + d * u
    onset = max([early] + [n + 1 for n in candidates.values()])
    return Answer(a, onset, early, phases, times, candidates)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int, nargs="+")
    parser.add_argument("--details", action="store_true")
    args = parser.parse_args()
    for a in args.a:
        ans = solve(a)
        print(f"a={a}  period={3*a}  onset={ans.onset}  bound={ans.bound}")
        if args.details:
            for u in sorted(ans.phases):
                print(f"  u={u}  phase={ans.phases[u]}  times={ans.times.get(u)}"
                      f"  late_candidate={ans.candidates.get(u)}")
