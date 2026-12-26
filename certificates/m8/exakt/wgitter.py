"""Bedingungen an die Gewichte (ganzzahlig, unabhaengig) und reduzierte Basis des Loesungsgitters. Unbekannte: w_b der Bahnen in Bedingungen und die Einheit u (w = u auf optimalen Bahnen)."""
import pickle, sys
from elim import *
import flint
def eliminiere(gl):
    """gl: Liste (z, w, c); Rueckgabe Pivotliste und unabhaengige Bedingungen (dict Bahn -> Koeffizient, Konstante) nur in w"""
    zl = [(dict(z), {a: int(b) for a, b in w.items()}, int(c)) for z, w, c in gl]; sp = {}
    for i, (z, _, _) in enumerate(zl):
        for a in z: sp.setdefault(a, set()).add(i)
    akt = {i for i in range(len(zl)) if zl[i][0]}; rest = [i for i in range(len(zl)) if not zl[i][0]]; piv = []; maxk = 1
    while akt:
        best = None
        for i in akt:
            z = zl[i][0]
            for a, b in z.items():
                if abs(b) == 1:
                    k = (len(sp[a]) - 1) * (len(z) - 1) + (1000000 if a[0] == "G" else 0)
                    if best is None or k < best[0]: best = (k, i, a)
            if best and best[0] == 0: break
        assert best is not None, "kein Pivot +-1"
        _, i, a = best; z, w, c = zl[i]; b = z[a]; akt.discard(i); piv.append((a, b, {x: y for x, y in z.items() if x != a}, dict(w), c))
        for x in z: sp[x].discard(i)
        for l in list(sp[a]):
            z2, w2, c2 = zl[l]; t = z2[a] * b
            for x, y in z.items():
                n_ = z2.get(x, 0) - t * y
                if n_: z2[x] = n_; sp[x].add(l); maxk = max(maxk, abs(n_))
                elif x in z2: del z2[x]; sp[x].discard(l)
            for x, y in w.items():
                n_ = w2.get(x, 0) - t * y
                if n_: w2[x] = n_
                else: w2.pop(x, None)
            zl[l] = (z2, w2, c2 - t * c)
            if not z2: akt.discard(l); rest.append(l)
    return piv, [(zl[j][1], zl[j][2]) for j in rest if zl[j][1] or zl[j][2]], maxk
if __name__ == "__main__":
    gl = pickle.load(open("gl.pkl", "rb")); piv, bed, maxk = eliminiere(gl); print("Pivots", len(piv), "Bedingungen (mit Wiederholung)", len(bed), "groesster Koeffizient", maxk); assert all(w for w, c in bed)
    V = sorted({b for w, _ in bed for b in w}); pv = {b: i for i, b in enumerate(V)}; print("Bahnen in Bedingungen", len(V))
    # homogen: Konstante mal u (w = 1 <-> u)
    A = [[0] * (len(V) + 1) for _ in bed]
    for i, (w, c) in enumerate(bed):
        for b, v in w.items(): A[i][pv[b]] = v
        A[i][-1] = c
    A = flint.fmpz_mat(A); H = A.hnf(); rg = A.rank(); print("Rang", rg); H = [[int(H[i, j]) for j in range(len(V) + 1)] for i in range(rg)]
    N, nul = flint.fmpz_mat(H).nullspace(); N = [[int(N[i, j]) for j in range(nul)] for i in range(len(V) + 1)]; print("Kern", nul)
    # saturierte Basis des Kerngitters: Kern ueber Z mit Hilfe der transformierten HNF
    n = len(V) + 1; B = flint.fmpz_mat([[H[i][j] for i in range(rg)] + [int(j == k) for k in range(n)] for j in range(n)]); Hb = B.hnf(); zl = [[int(Hb[i, rg + k]) for k in range(n)] for i in range(n) if all(int(Hb[i, j]) == 0 for j in range(rg))]; print("Gitterbasis", len(zl), "groesster Eintrag", max(abs(x) for z in zl for x in z))
    L = flint.fmpz_mat(zl).lll(); L = [[int(L[i, j]) for j in range(n)] for i in range(len(zl))]; print("nach LLL: groesster Eintrag", max(abs(x) for z in L for x in z)); eins = [1] * n
    for h in H: assert sum(a * b for a, b in zip(h, eins)) == 0
    for z in L:
        for h in H: assert sum(a * b for a, b in zip(h, z)) == 0
    pickle.dump((V, L, H), open("wgitter.pkl", "wb"))
