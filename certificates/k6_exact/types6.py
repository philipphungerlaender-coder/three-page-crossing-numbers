"""Types of b-vertices for m = 6: costs, symmetries, orbits. Same numbering as in BookCrossing/K6/Exact/Cost.lean.

A type is t = 729 g + c. The vertex lies in the gap g (gap 0 is in front of the first a-vertex, and the gap after the last
a-vertex is identified with it), and its edge to the a-vertex (g + i) mod 6 is on the page (c // 3^i) mod 3.
"""
import itertools
import numpy as np

N = 4374


def digits(c):
    return [c // 3**i % 3 for i in range(6)]


def alternate(x, y, u, v):
    """The chords with the endpoints x, y and u, v cross."""
    lo, hi = min(x, y), max(x, y)
    return (lo < u < hi) != (lo < v < hi)


def crossing_matrix(p, q):
    """0/1 matrix: the edges a_i - p and a_j - q cross if they are on the same page. The a-vertices are at 10, 20, ..., 60."""
    a = [10 * (i + 1) for i in range(6)]
    return np.array([[i != j and alternate(a[i], p, a[j], q) for j in range(6)] for i in range(6)], dtype=np.int64)


def costs():
    """Matrix of the costs of all pairs of types, counted from the definition of a crossing."""
    # one-hot vectors of the page functions for every gap
    P = np.zeros((6, 729, 6, 3), dtype=np.int64)
    for g in range(6):
        for c in range(729):
            for i, q in enumerate(digits(c)):
                P[g, c, (g + i) % 6, q] = 1
    P = P.reshape(6, 729, 18)
    D = np.zeros((N, N), dtype=np.uint8)
    for g in range(6):
        for h in range(6):
            if g != h:
                x = [crossing_matrix(10 * g + 5, 10 * h + 5)]
            else:
                x = [crossing_matrix(10 * g + 4, 10 * g + 6), crossing_matrix(10 * g + 6, 10 * g + 4)]
            blocks = [P[g] @ np.kron(X, np.eye(3, dtype=np.int64)) @ P[h].T for X in x]
            D[729 * g:729 * g + 729, 729 * h:729 * h + 729] = np.minimum.reduce(blocks)
    assert (D == D.T).all()
    return D


def group():
    """The 72 symmetries as permutations of the types: rotations, reflection, permutations of the pages."""
    code = lambda f: sum(x * 3**i for i, x in enumerate(f))
    maps = []
    for r in range(6):
        for ref in (False, True):
            for pi in itertools.permutations(range(3)):
                m = np.zeros(N, dtype=np.int64)
                for c in range(729):
                    f = digits(c)[::-1] if ref else digits(c)
                    d = code([pi[x] for x in f])
                    for g in range(6):
                        m[729 * g + c] = 729 * (((6 - g if ref else g) + r) % 6) + d
                maps.append(m)
    return np.array(maps)


def orbits(D, G):
    """Ranks of the orbits and their first elements. Orbits with few types of cost 0 come first."""
    first = G.min(axis=0)
    reps = sorted(set(first.tolist()), key=lambda x: (int((D[x] == 0).sum()), x))
    rank = {x: r for r, x in enumerate(reps)}
    return reps, np.array([rank[x] for x in first.tolist()])


def order_cost(s, t):
    """Crossings of two vertices of the types s and t in the same gap, s in front of t."""
    f, g = digits(s % 729), digits(t % 729)
    X = crossing_matrix(4, 6)
    return sum(int(X[i, j]) for i in range(6) for j in range(6) if f[i] == g[j])


def cyclic_first(P):
    """The elements of P, starting with three elements of one gap that cannot be ordered."""
    better = lambda s, t: s // 729 == t // 729 and order_cost(s, t) < order_cost(t, s)
    for i, j, k in itertools.permutations(range(len(P)), 3):
        if better(P[i], P[j]) and better(P[j], P[k]) and better(P[k], P[i]):
            return [P[i], P[j], P[k]] + [P[x] for x in range(len(P)) if x not in (i, j, k)]
    raise ValueError(f"{P} can be ordered")


def save(directory):
    D = costs()
    G = group()
    for m in G:
        assert (D[np.ix_(m, m)] == D).all()
    reps, rank = orbits(D, G)
    D.tofile(f"{directory}/costs.bin")
    rank.astype(np.uint16).tofile(f"{directory}/ranks.bin")
    return D, reps, rank
