"""Steps.lean: short ways to rearrange the digits of the tables.

The product of two rows of the certificate is a number whose digits belong to the pages of some edges. For the sum over all drawings the digits have to be moved to the places of these edges.
The program searches the sequence of moves with the least estimated cost in the Lean kernel (shortest path, with a simple model for the time of an operation with large numbers).

    python3 steps.py DIRECTORY
"""
import heapq, sys
from functools import lru_cache
STEP, BYTE, FIXED = 12.0, 1/3000, 8                          # microseconds per operation and per byte; the edges 8 to 11 have fixed pages
EDGE = [8, 9, 5, 0, 3, 2, 10, 6, 4, 7, 1, 11]                # number of the edge between the vertices i of the first part and j of the second part, at place 4 i + j
size = lambda top: 6*3**(top + 1) if top >= 0 else 6         # bytes of a number with the digits 0 to top

@lru_cache(None)
def best(goal, places=9):
    """goal[k]: edge of digit k (at least FIXED: fixed page). State: place of every digit, -1 if it is fixed and done, 100 + e if it is at its goal e. Result: list of moves (kind, from, to)"""
    n = len(goal); queue = [(0, 0, tuple(range(n)), ())]; seen = set(); z = 0
    while queue:
        cost, _, state, moves = heapq.heappop(queue)
        if state in seen: continue
        seen.add(state)
        if all(s == -1 or s >= 100 for s in state): return moves
        used = [s if s < 100 else s - 100 for s in state if s != -1]; g = size(max(used))
        for k, s in enumerate(state):
            if s == -1 or s >= 100: continue
            rest = [x for x in used if x != s]; r = max(rest) if rest else -1; e = goal[k]; free = min(x for x in range(20) if x not in rest and x != s)
            if e >= FIXED: new, c, move = -1, cost + 2*STEP + BYTE*(0.67*g + size(max(r, 0))*0.67), ('f', s, e)
            else:
                t = e if e not in rest else free             # directly to the goal, or to the lowest free place
                if t == free != e and e in rest and t >= places: continue
                h = size(max(r, t)); c = cost + 10*STEP + BYTE*(3*0.67*g + 3*0.5*size(max(r, 0)) + 0.33*h + 1.0*h*1.5); new, move = (100 + e, ('f', s, e)) if e not in rest else (t, ('m', s, t))
            new = state[:k] + (new,) + state[k + 1:]
            if new not in seen: z += 1; heapq.heappush(queue, (c, z, new, moves + (move,)))

def steps(edges):
    """list of steps for Lean; every step contains the places that are in use besides the moved digit"""
    used = set(range(len(edges))); place = list(used); out = []
    for kind, s, e in best(tuple(min(x, FIXED) for x in edges)):
        k = place.index(s); used.discard(s); rest = sorted(used, reverse=True)
        if kind == 'f': e = edges[k]; place[k] = None
        else: place[k] = e
        if kind == 'm' or e < FIXED: used.add(e)
        out.append(f".{kind} {s} {e} [{', '.join(map(str, rest))}]")
    return "[" + ", ".join(out) + "]"

def nested(f, dims, index=()):
    if len(index) == len(dims): return f(*index)
    return "[" + (",\n" if len(index) < len(dims) - 1 else ", ").join(nested(f, dims, index + (k,)) for k in range(dims[len(index)])) + "]"
def table(pairs): return steps([EDGE[4*i + j] for i, j in pairs][::-1])
def t1(i0, i1, j2, j3): return "[]" if i0 == i1 or j2 >= j3 else table([(i, j) for j in (j2, j3) for i in (i0, i1, 3 - i0 - i1)])
def t2(i0, j0, j1, j2): return "[]" if len({j0, j1, j2}) < 3 else table([(i, j) for i in range(3) if i != i0 for j in (j0, j1, j2, 6 - j0 - j1 - j2)])
def t3(i0, j0, j1, j2):
    if len({j0, j1, j2}) < 3: return "[]"
    i1, i2 = [i for i in range(3) if i != i0]; return table([(i1, j0), (i1, j1), (i0, j2), (i1, j2), (i2, j0), (i2, j1), (i0, 6 - j0 - j1 - j2), (i2, 6 - j0 - j1 - j2)])

if __name__ == "__main__":
    typ = "List (List (List (List (List Step))))"
    o = ["import BookCrossing.Flag.Sched", "/-! Numbers of the edges and lists of steps for the rearrangements, found by a search for short computations. Every list is checked in `Word.lean`. -/", "namespace BookCrossing.Flag",
         "/-- number of the edge between the vertices `i` of the first part and `j` of the second part, at place `4 * i + j`; the edges 8 to 11 have fixed pages -/", f"def edL : List Nat := {EDGE}",
         "/-- steps for `t1`; indices `i0, i1, j2, j3` -/", f"def sch1 : {typ} := " + nested(t1, (3, 3, 4, 4)), "/-- steps for `t2`; indices `i0, j0, j1, j2` -/", f"def sch2 : {typ} := " + nested(t2, (3, 4, 4, 4)),
         "/-- steps for `t3`; indices `i0, j0, j1, j2` -/", f"def sch3 : {typ} := " + nested(t3, (3, 4, 4, 4)), "end BookCrossing.Flag"]
    open(sys.argv[1] + "/Steps.lean", "w").write("\n".join(o) + "\n")
