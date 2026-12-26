"""Generate or independently check the published numerical artifacts.

Run from the project root with Python 3.10 or later. No third-party packages.
"""

from __future__ import annotations

import argparse
import csv
import io
from pathlib import Path

from game import check_window, move_oracle, outcomes, required_size
from onset import Answer, cycles, neighbor, solve, split

HERE = Path(__file__).resolve().parent
# Transcribed numerical entries from Sopena, arXiv:1509.04199v2, Table 2.
OBSERVED = {
    4: (7, 2), 6: (9, 2), 8: (61, 6), 10: (193, 6), 12: (105, 10),
    14: (105, 8), 16: (313, 14), 18: (345, 10), 20: (397, 14),
    22: (425, 12), 24: (497, 26), 26: (1129, 16), 28: (1217, 28), 30: (585, 18),
}
ROWS = 4096
MAX_A = 512


def check(ok: bool, *details) -> None:
    if not ok:
        raise AssertionError(details)


def lower(t: int, k: int) -> int:
    cut = 3 * (1 << t) - 2
    early = 0 if t % 2 else 2
    return int((k >= cut and k % 3 == 1) or (k + 2 < cut and k % 3 == early))


def audit_columns(ans: Answer, x: bytearray, rows: int) -> tuple[int, int]:
    """Check every row and every complete block in the specified initial rectangle."""
    a = ans.a
    q, d, b = split(a)
    s = d.bit_length() - 1
    samples = [bytes(lower(t, k) for k in range(rows)) for t in range(s)]
    check(sorted(neighbor(u, b) for u in range(b)) == list(range(b)), a, "permutation")
    check(len(x) >= rows * a, a, "short input")
    count_even = count_odd = 0
    for r in range(a):
        col = x[r : rows * a : a]
        if r == 0:
            expected = bytes(k % 3 == (1 if s % 2 else 2) for k in range(rows))
            check(col == expected, a, r, "zero")
        elif r % d:
            t = (r & -r).bit_length() - 1
            check(col == samples[t], a, r, t, "lower")
            if t:
                for z in (r // 2, (a + r) // 2):
                    check(z & -z == 1 << (t - 1), a, r, z, "halving valuation")
            continue
        u = r // d
        v = neighbor(u, b)
        for parity, z in enumerate((r // 2, (a + r) // 2)):
            if parity == u % 2:
                check(z == d * v, a, u, "core halving")
            else:
                check(z & -z == q, a, u, "lower input")
        other = x[d * v : rows * a : a]
        for i in range(q, rows // 6):
            p0, p1, p2 = other[3 * i : 3 * i + 3]
            j = 6 * i
            prev, now = col[j - 2], col[j + 4]
            if u % 2:
                block = (not prev, prev and not p0, 0, not now, now, 0)
                update = p1 or (prev and not p0)
                count_odd += 1
            else:
                block = (0, prev, not prev and not p1, 0, now, not now)
                update = p1 or (prev and not p2)
                count_even += 1
            check(col[j : j + 6] == bytes(block) and now == update, a, u, i, "transition")
            if 12 * i + 16 < rows:
                val = other[6 * i + 4] or (((u ^ v) & 1) and col[12 * i + 4])
                check(col[12 * i + 10] == val == col[12 * i + 16], a, u, i, "pair")
        if u in ans.times:
            tm = ans.times[u]
            states = col[6 * q + 4 :: 6]
            if tm.first < q + len(states):
                check(states.index(1) + q == tm.first, a, u, "first")
            else:
                check(1 not in states, a, u, "no early first")
            if tm.start < q + len(states):
                check(q + states.rfind(b"\x00") + 1 == tm.start, a, u, "start")
        elif u:
            check(1 not in col[6 * q + 4 :: 6], a, u, "unseeded")
    # Compare the phase in every column with the direct certified tail.
    k = (ans.onset + a - 1) // a
    for r in range(a):
        j = ans.phases[r // d] if r % d == 0 else 1
        for h in range(k, k + 3):
            check(x[h * a + r] == (h % 3 == j), a, r, h, "tail phase")
    return count_even, count_odd


def twice_odd_formula(b: int) -> int:
    """Onset at a = 2b for odd b >= 3, as in Misere.twice_odd_log."""
    if b < 3 or not b % 2:
        raise ValueError("b must be odd and at least 3")
    h = (b - 1).bit_length() - 2
    t = ((b - 1) & -(b - 1)).bit_length() - 1
    w = (1 << h) * (1 if t % 2 else 2)
    return (6 * (w - 1) + 1) * (2 * b) + 2 * (b - (1 << (h + 1))) + 1


def record(a: int, rows: int) -> tuple[dict, tuple[int, int]]:
    # Determine the candidate from the small prefix alone. Compute a new,
    # separate array for the direct window certificate.
    ans = solve(a)
    q, d, b = split(a)
    n = ans.onset
    check(n <= ans.bound, a, n, ans.bound)
    if a >= 4:
        check(n >= a + 3, a, "nonzero lower bound")
    if q == 1 and b > 1:
        check(n == twice_odd_formula(b), a, "twice an odd number")
    if q >= 2:
        low = (3 * q - 5) * a + (a - q) + 1
        check(n >= low, a, "lower bound")
        if b == 1:
            check(n == low == 3 * a * (a - 3) // 2 + 1, a, "power of two")
    size = max(required_size(a, n), rows * a)
    x = outcomes(a, size)
    oracle_size = min(16 * a, size)
    check(x[:oracle_size] == move_oracle(a, oracle_size), a, "move oracle")
    shift_count, phase_count = check_window(a, n, x)
    if a in OBSERVED:
        check(OBSERVED[a] == (n, shift_count), a, "Table 2", n, shift_count)
    blocks = audit_columns(ans, x, rows)
    data = dict(a=a, s=d.bit_length() - 1, b=b, period=3 * a, onset=n,
                shift_mismatches=shift_count, phase_exceptions=phase_count,
                prefix_onset=ans.prefix_onset, nonzero_cycles=len(cycles(b)),
                active_columns=len(ans.times), direct_heaps=size,
                certificate_heaps=required_size(a, n), bound=ans.bound)
    return data, blocks


def csv_string(records: list[dict]) -> str:
    buf = io.StringIO()
    out = csv.DictWriter(buf, fieldnames=list(records[0]), lineterminator="\n")
    out.writeheader()
    out.writerows(records)
    return buf.getvalue()


def compare_or_write(filename: str, data: str, generate: bool) -> None:
    path = HERE / filename
    if generate:
        path.write_text(data, encoding="utf-8", newline="\n")
    else:
        check(path.read_text(encoding="utf-8") == data, filename, "output differs")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true", help="regenerate the committed artifacts")
    parser.add_argument("--quick", action="store_true", help="check Table 2 and all even steps through 80")
    args = parser.parse_args()
    if args.quick and args.generate:
        parser.error("regeneration requires the full range")
    data, table = [], []
    evens = odds = 0
    last = 80 if args.quick else MAX_A
    for a in range(2, last + 1, 2):
        row, (ne, no) = record(a, ROWS)
        data.append(row)
        evens += ne
        odds += no
        if a in OBSERVED:
            table.append(dict(a=a, printed_preperiod=OBSERVED[a][0], direct_preperiod=row["onset"],
                              printed_exceptions=OBSERVED[a][1], shift_mismatches=row["shift_mismatches"],
                              phase_exceptions=row["phase_exceptions"]))
        if a % 32 == 0 or a == last or row["onset"] > 10_000_000:
            print(f'Passed through a={a}, onset={row["onset"]}', flush=True)
    compare_or_write("table2.csv", csv_string(table), args.generate)
    if args.quick:
        with (HERE / "periods.csv").open(encoding="utf-8", newline="") as src:
            stored = list(csv.DictReader(src))
        check([{k: str(v) for k, v in row.items()} for row in data] == stored[:len(data)],
              "short run differs from periods.csv")
    else:
        for b in range(3, 2002, 2):
            check(solve(2 * b).onset == twice_odd_formula(b), b, "additional formula check")
    greatest = max(data, key=lambda x: x["onset"])
    summary = (
        f"All {len(data)} even steps from 2 through {last} passed.\n"
        f"Table 2 checked for all {len(table)} printed steps.\n"
        f"Direct heaps in the independent window/structure runs: {sum(r['direct_heaps'] for r in data)}\n"
        f"First {ROWS} rows in every column checked; row indices start at zero.\n"
        f"Even-index core blocks checked: {evens}\n"
        f"Odd-index core blocks checked: {odds}\n"
        f"Largest onset in this range: {greatest['onset']} at a={greatest['a']}.\n"
        "All exact-onset calculations agreed with the direct finite-window certificate.\n"
    )
    if not args.quick:
        summary += ("The twice-odd formula agreed with the timing algorithm for all 1,000 odd b "
                    "from 3 through 2,001.\n")
        compare_or_write("periods.csv", csv_string(data), args.generate)
        compare_or_write("summary.txt", summary, args.generate)
    print(summary, end="")


if __name__ == "__main__":
    main()
