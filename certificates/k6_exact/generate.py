"""Creates Tab.lean, LV.lean, Parts.lean and Run/*.lean in BookCrossing/K6/Exact.

    python3 generate.py [target folder]

Needs numpy and g++. The Lean files contain no results that have to be trusted: the kernel repeats both searches.
"""
import subprocess
import sys
import tempfile
from pathlib import Path

import types6

HERE = Path(__file__).resolve().parent
OUT = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE.parents[1] / "BookCrossing" / "K6" / "Exact"
N = 4374
HEAD = "/-! Created by `certificates/k6_exact/generate.py`. -/\n"
PART = 4500       # largest estimated time of a part of the first search in ms, if it can be divided
RANGE = 4000      # largest number of sets in a range of the second search, if it can be divided
FILE1, FILE2 = 10000, 12000  # the same for a whole file


def lean(name, text, imports=()):
    path = OUT / f"{name}.lean"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("".join(f"import {m}\n" for m in imports) + HEAD + "namespace BookCrossing.K6.Exact\n" + text + "end BookCrossing.K6.Exact\n")


def group(items, cost, limit):
    """Consecutive items with a total cost of at most `limit`; a single item may cost more."""
    out, total = [], 0
    for x in items:
        if out and total + cost(x) <= limit:
            out[-1].append(x)
            total += cost(x)
        else:
            out.append([x])
            total = cost(x)
    return out


def main():
    with tempfile.TemporaryDirectory() as tmp:
        _, reps, rank = types6.save(tmp)
        subprocess.run(["g++", "-O3", "-march=native", "-o", f"{tmp}/search", str(HERE / "search.cpp")], check=True)
        print(subprocess.run([f"{tmp}/search"], cwd=tmp, check=True, capture_output=True, text=True).stdout, end="")
        steps = [l.split() for l in open(f"{tmp}/costs1.txt")]
        sets = [list(map(int, l.split())) for l in open(f"{tmp}/sets.txt")]

    # tables
    positions = sum(s << (13 * pow(2, 9 * s + 8, 4397)) for s in range(N))
    ranks = sum(int(r) << (9 * t) for t, r in enumerate(rank))
    lean("Tab", f"/-- positions of the powers of two, indexed by the residue modulo 4397 -/\ndef TB : Nat := {hex(positions)}\n"
         f"/-- the rank of the orbit of every type -/\ndef RK : Nat := {hex(ranks)}\n"
         f"/-- the first element that is treated for every rank -/\ndef roots : List Nat := {reps}\n")

    # the sets with energy -1, sets with many larger sets first
    sets.sort(key=lambda x: (-x[0], x[1:]))
    LV = [types6.cyclic_first(P) if len(P) <= 5 else P for _, *P in sets]
    rows = [", ".join(f"({sum(P)}, {P})" for P in LV[i:i + 6]) for i in range(0, len(LV), 6)]
    lean("LV", "/-- The sets with energy -1 at which the first search stops, with their sums. In the sets with four or five elements the first three elements cannot be ordered. -/\n"
         "def LV : List (Nat × List Nat) := [" + ",\n  ".join(rows) + "]\n")

    # parts of the first search: (rank, first element, lo, hi, cost)
    parts = []
    for r, x in enumerate(reps):
        own = [(int(s), float(c)) for r2, _, s, c in steps if int(r2) == r]
        blocks = group(own, lambda y: y[1], PART) or [[]]
        cuts = [0] + [b[0][0] for b in blocks[1:]] + [N]
        parts += [(r, x, lo, hi, sum(c for _, c in b)) for lo, hi, b in zip(cuts, cuts[1:], blocks)]
    # ranges of the second search: (start, length, cost)
    ranges, start = [], 0
    for b in group([P[0] + 30 for P in sets], lambda y: y, RANGE):
        ranges.append((start, len(b), sum(b)))
        start += len(b)

    for old in (OUT / "Run").glob("*.lean"):
        old.unlink()
    imports = ("BookCrossing.K6.Exact.Search", "BookCrossing.K6.Exact.LV")
    names = []
    for i, f in enumerate(group(parts, lambda p: p[4], FILE1)):
        names.append(f"Run/A{i:02d}")
        lean(names[-1], "set_option Elab.async false\n" + "".join(f"theorem a{r}_{lo} : part1 LV {r} {x} {lo} {hi} = true := by decide +kernel\n" for r, x, lo, hi, _ in f), imports)
    for i, f in enumerate(group(ranges, lambda p: p[2], FILE2)):
        names.append(f"Run/B{i:02d}")
        lean(names[-1], "set_option Elab.async false\n" + "".join(f"theorem b{a} : range2 LV {a} {n} = true := by decide +kernel\n" for a, n, _ in f), imports)

    # all parts together
    text = "theorem parts : ∀ r, r < 70 → ∃ L, Parts r 0 L := by\n  intro r hr\n  match r, hr with\n"
    for r in range(len(reps)):
        own = [p for p in parts if p[0] == r]
        text += f"  | {r}, _ => exact ⟨{[p[3] for p in own]}, " + ", ".join(f"a{r}_{p[2]}" for p in own) + ", rfl⟩\n"
    text += "  | r + 70, h => exact absurd h (by omega)\n"
    text += f"theorem ranges : Ranges LV 0 {[n for _, n, _ in ranges]} :=\n  ⟨" + ", ".join(f"b{a}" for a, _, _ in ranges) + f", (by decide +kernel : LV.length ≤ {len(LV)})⟩\n"
    lean("Parts", text, ("BookCrossing.K6.Exact.Lower",) + tuple("BookCrossing.K6.Exact." + n.replace("/", ".") for n in names))
    print(f"{len(parts)} parts of the first search, {len(ranges)} ranges of the second search, {len(names)} files")


if __name__ == "__main__":
    main()
