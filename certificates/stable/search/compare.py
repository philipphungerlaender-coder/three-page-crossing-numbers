"""Compares the tables results.txt, results_start.txt and results_gain.txt for m = 1 (mod 3) with Theorem 2 of the paper:
the least number of crossings found by the local search and U(m, n) - g(m, n)."""
import os, sys
from gain import U, best

H = os.path.dirname(os.path.abspath(__file__)); found = {}
for f in ("results.txt", "results_start.txt", "results_gain.txt"):
    for line in open(os.path.join(H, f)):
        w = line.split()
        if w and w[0].isdigit():
            m, n, c = int(w[0]), int(w[1]), int(w[3])
            if m % 3 == 1 and m <= n: found[m, n] = min(c, found.get((m, n), c))
other = 0; number = [0, 0, 0]
for (m, n), c in sorted(found.items()):
    g, i, k, l = best(m, n); number[i] += 1
    if c != U(m, n) - g: other += 1; print(f"K_{{{m},{n}}}: found {c}, U - g = {U(m, n) - g}")
print(f"{len(found)} pairs, m from {min(m for m, _ in found)} to {max(m for m, _ in found)}, n / m^2 at most {max(n / m / m for m, n in found):.3f}. "
      f"In {len(found) - other} of them the search found exactly U - g crossings.")
print(f"The maximum in the definition of g is attained for i = 0, 1, 2 in {number[0]}, {number[1]} and {number[2]} pairs (if there are several, the largest i is counted).")
sys.exit(other != 0)
