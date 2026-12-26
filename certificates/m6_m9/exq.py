"""Exakter Teil: Zeilen Q(t) = P(e_{0,id}, t) = sum_p q_p(h, T_p) der numerischen Loesung, symmetrisch gemacht und auf ein Raster gerundet, so dass alle erzwungenen Werte genau stimmen.
Aufruf: loesung.npz aus.npz N  (Raster 1/N), Umgebung GRAM wie in exakt_ad.py"""
from exakt_ad import *
from fractions import Fraction as Fr
def tafeln(s, datei):
    z = np.load(datei, allow_pickle=True); s.K = [np.array(a, float) for a in z["K"]]; s.W = [s.funk(b, k) for b, k in enumerate(s.K)]; s.setz(); Z = [np.array(a, float) for a in z["Z"]]; return s.k12(Z), z
class Exakt:
    def __init__(s, e, h):
        """e: ExAd (nur Geometrie), h: Gram-Vorgabe"""
        s.e = e; r = e.r; s.m = m = e.m; s.k = k = m // 3; s.n2 = n2 = r.n2; s.h = h; pot = 3 ** np.arange(m); s.I = np.repeat([2, 1, 0], k); s.II = s.I.copy(); s.II[0], s.II[-1] = s.I[-1], s.I[0]; s.X = [sum(1 << i for i in range(m) if s.I[i] == c) for c in range(3)]
        # Indexmenge (p, h, T), tau: (p+1, h+k, T), rho: (2-p, -h, rev T)
        n = 3 * m * n2; s.n = n; ix = np.arange(n); p, hh, T = ix // (m * n2), ix // n2 % m, ix % n2; s.tau = (p + 1) % 3 * m * n2 + (hh + k) % m * n2 + T; s.rho = (2 - p) * m * n2 + (-hh) % m * n2 + r.rev[T]
        s.par = -np.ones((n, 2), int); s.ko = np.zeros((n, 2), int); c = 0; fert = np.zeros(n, bool)                      # q[i] = sum ko * x[par]
        for i in range(n):
            if fert[i]: continue
            o = [i, s.tau[i], s.tau[s.tau[i]]]; sp = [s.rho[j] for j in o]
            fix = [j for j in o if s.rho[j] == j]
            if fix or sp[0] in o:                                                                       # Bahn der Laenge 3: q = (-2x, x, x)
                assert len(fix) == 1; f = fix[0]; s.par[f, 0] = c; s.ko[f, 0] = -2
                for j in o:
                    if j != f: s.par[j, 0] = c; s.ko[j, 0] = 1
                fert[o] = True; c += 1
            else:
                for L in (o, sp):
                    s.par[L[0], 0] = c; s.ko[L[0], 0] = 1; s.par[L[1], 0] = c + 1; s.ko[L[1], 0] = 1; s.par[L[2]] = (c, c + 1); s.ko[L[2]] = (-1, -1)
                fert[o] = True; fert[sp] = True; c += 2
        s.np = c
    def ix(s, p, h, T): return p * s.m * s.n2 + h * s.n2 + T
    def aus_kern(s, K1, K2):
        """q_p(h, T) aus den Kerntafeln, projiziert auf q o rho = q, Summe ueber tau = 0"""
        m = s.m; q = np.zeros((3, m, s.n2)); rv = s.e.r.rev
        for h in range(m):
            if h <= m // 2: A, B = K1[h], K2[h]
            else: A, B = K1[m - h][np.ix_(rv, rv)], K2[m - h][np.ix_(rv, rv)]
            for p in range(3): q[p, h] = A[s.X[p]] + sum(B[s.X[c]] for c in range(3) if c != p)
        q = q.reshape(-1); s.roh = q.copy(); q = (q + q[s.rho]) / 2; q = q - (q + q[s.tau] + q[s.tau[s.tau]]) / 3; return q
    def wert(s, q, h, f):
        """Q(t) fuer t = (h, f), f Feld von Folgen (Nummern)"""
        ms = s.e.r.msk[f]; return sum(q[s.ix(p, h, ms[:, p])] for p in range(3))
    def gleichungen(s):
        """Liste (h, f, Wert): Gram-Werte und erzwungene Paare"""
        e, r, m = s.e, s.e.r, s.m; pot = 3 ** np.arange(m); G = {}
        def dazu(h, f, v):
            v = Fr(v).limit_denominator(10 ** 6); assert G.get((h, f), v) == v, ("Widerspruch", h, f, v, G[(h, f)]); G[(h, f)] = v
        for (d, p), v in s.h.items():
            for x in (s.I, s.II):
                dazu(d, int(np.array(p)[x] @ pot), v)
                # Spiegelbild: Abstand -d
                y = np.array([2, 1, 0])[np.array(p)[x][::-1]]; dazu((-d) % m, int(y @ pot), v)
        alle = np.arange(r.n3, dtype=np.int32); n = r.n3
        def ko(g, f, h):
            d = (h - g) % m; F = np.full(n, f, np.int32)
            if d == 0: return np.minimum(r.cwert(np.zeros(n, np.int32), F, alle), r.cwert(np.zeros(n, np.int32), alle, F))
            return r.cwert(np.full(n, d, np.int32), F, alle) if d <= m // 2 else r.cwert(np.full(n, m - d, np.int32), alle, F)
        for t in optimal(r):
            g0, f0 = t[0]; assert g0 == 0 and f0 in (int(s.I @ pot), int(s.II @ pot))
            for h in range(m):
                c = [ko(g, f, h) for g, f in t]; S = sum(c); z = np.flatnonzero(S < 3 * e.lam + 1e-9)
                for f in z: dazu(h, int(f), int(c[0][f]) - Fr(e.lam))
        return G
    def loese(s, q, N, G, pruef=None, versuche=400):
        """rundet auf das Raster 1/N mit genauen Gleichungen (Elimination mit Pivots +-1)"""
        x0 = np.zeros(s.np); cnt = np.zeros(s.np)                                                     # Startwerte der Parameter
        for j in range(2):
            i = np.flatnonzero((s.par[:, j] >= 0) & ((s.ko != 0).sum(1) == 1) & (j == 0)); np.add.at(x0, s.par[i, 0], q[i] / s.ko[i, 0]); np.add.at(cnt, s.par[i, 0], 1)
        x0 /= cnt; Z = []
        for (h, f), v in sorted(G.items()):
            z = {}
            for p in range(3):
                i = s.ix(p, h, s.e.r.msk[f, p])
                for j in range(2):
                    if s.ko[i, j]: z[int(s.par[i, j])] = z.get(int(s.par[i, j]), 0) + int(s.ko[i, j])
            z = {a: b for a, b in z.items() if b}; Z.append((z, v * N))
        print("Gleichungen", len(Z), "groesste Abweichung der Startwerte", max(abs(sum(b * x0[a] for a, b in z.items()) - float(v) / N) for z, v in Z))
        hfg = np.zeros(s.np, int)
        for z, _ in Z:
            for a in z: hfg[a] += 1
        piv = []; Z = sorted(Z, key=lambda zv: len(zv[0])); fest = {}
        offen = [(dict(z), v) for z, v in Z]; spalten = {}
        for i, (z, _) in enumerate(offen):
            for a in z: spalten.setdefault(a, set()).add(i)
        akt = set(range(len(offen)))
        while akt:
            # Zeile mit wenigsten Eintraegen, darin Pivot +-1 mit kleinster Spalte
            best = None
            for i in akt:
                z, v = offen[i]
                if not z: assert v == 0, "Gleichungen widersprechen sich"; continue
                for a, b in z.items():
                    if abs(b) == 1:
                        k = (len(spalten[a]) - 1) * (len(z) - 1)
                        if best is None or k < best[0]: best = (k, i, a)
                if best and best[0] == 0: break
            akt = {i for i in akt if offen[i][0]}
            if best is None: assert not akt, "kein Pivot +-1"; break
            _, i, a = best; z, v = offen[i]; b = z[a]; z = {x: y * b for x, y in z.items()}; v = v * b; piv.append((a, {x: y for x, y in z.items() if x != a}, v)); akt.discard(i)
            for x in z: spalten[x].discard(i)
            for l in list(spalten[a]):
                w, u = offen[l]; t = w[a]
                for x, y in z.items():
                    n_ = w.get(x, 0) - t * y
                    if n_: w[x] = n_; spalten[x].add(l)
                    elif x in w: del w[x]; spalten[x].discard(l)
                offen[l] = (w, u - t * v)
        print("Pivots", len(piv), "groesste Zeile", max(len(z) for _, z, _ in piv), "groesster Faktor", max(max(map(abs, z.values()), default=0) for _, z, _ in piv)); xi = np.rint(x0 * N).astype(object); xi = [int(a) for a in xi]
        # Rundung der freien Variablen so, dass die Pivots nahe an den Startwerten liegen: einige Durchlaeufe mit kleinsten Quadraten
        P = {a for a, _, _ in piv}; fr = sorted({x for _, z, _ in piv for x in z if x not in P}); pos = {x: i for i, x in enumerate(fr)}; import scipy.sparse as sp, scipy.sparse.linalg as sl
        rows, cols, vals, rhs = [], [], [], []
        for j, (a, z, v) in enumerate(piv[::-1]):
            pass
        erg = {}
        def rueck(xi):
            for a, z, v in reversed(piv):
                y = v - sum(b * xi[x] for x, b in z.items()); assert y.denominator == 1, y; xi[a] = int(y)
            return xi
        # vorab: x0 auf die Loesungsmenge projizieren (reell)
        A = sp.lil_matrix((len(Z), s.np)); bb = np.zeros(len(Z))
        for j, (z, v) in enumerate(Z):
            for a, b in z.items(): A[j, a] = b
            bb[j] = float(v) / N
        A = A.tocsr(); y = sl.lsqr(A, bb - A @ x0, atol=1e-14, btol=1e-14, iter_lim=10000)[0]; x0 = x0 + y; print("Projektion", np.abs(y).max(), "Rest", np.abs(A @ x0 - bb).max())
        def qv(xi): return np.array([sum(int(s.ko[i, j]) * xi[s.par[i, j]] for j in range(2) if s.ko[i, j]) for i in range(s.n)], dtype=np.int64)
        if pruef is not None:                                                                       # mehrere Rundungen probieren, bis alle Abstaende an den optimalen Typen >= 0 sind
            rng = np.random.default_rng(1); best = None; ko = s.ko; pa = np.maximum(s.par, 0)
            for vers in range(versuche):
                u = rng.uniform(-1, 1, s.np) * min(0.45, 0.02 * vers); xi = [int(a) for a in np.rint(x0 * N + u)]; xi = rueck(xi); x_ = np.array(xi, dtype=np.int64); qi = ko[:, 0] * x_[pa[:, 0]] + ko[:, 1] * x_[pa[:, 1]]; mi = pruef(qi)
                if best is None or mi > best[0]: best = (mi, xi, vers)
                if mi >= 0: break
            print("Versuche", vers + 1, "kleinster Abstand (1/N)", best[0]); xi = best[1]
        else: xi = [int(a) for a in np.rint(x0 * N)]; xi = rueck(xi)
        xa = np.array([float(a) for a in xi]) / N; ab = np.abs(xa - x0); print("Rundung: groesste Aenderung", ab.max(), "Pivots", max(ab[a] for a, _, _ in piv)); qi = np.array([sum(int(s.ko[i, j]) * xi[s.par[i, j]] for j in range(2) if s.ko[i, j]) for i in range(s.n)], dtype=np.int64)
        for (h, f), v in G.items(): assert sum(int(qi[s.ix(p, h, s.e.r.msk[f, p])]) for p in range(3)) == v * N, (h, f, v)
        return qi, x0
if __name__ == "__main__":
    datei, aus, N = sys.argv[1], sys.argv[2], int(sys.argv[3]); h = eval(os.environ["GRAM"], {"Fr": Fr}); m = int(np.load(datei, allow_pickle=True)["m"]); e = ExAd(m, laut=False); (K1, K2), z = tafeln(e, datei); print("t", z["t"]); s = Exakt(e, h); q = s.aus_kern(K1, K2)
    f = np.arange(e.n3); print("Projektion aendert Q um", max(np.abs(s.wert(q, h_, f) - s.wert(s.roh, h_, f)).max() for h_ in range(m))); G = s.gleichungen(); print("Gleichungen", len(G)); 
    r = e.r; alle = np.arange(r.n3, dtype=np.int32); pot = 3 ** np.arange(m); SL = []
    for f0 in (int(s.I @ pot), int(s.II @ pot)):
        F = np.full(r.n3, f0, np.int32)
        for h_ in range(m): c = np.minimum(r.cwert(np.zeros(r.n3, np.int32), F, alle), r.cwert(np.zeros(r.n3, np.int32), alle, F)) if h_ == 0 else r.cwert(np.full(r.n3, h_, np.int32), F, alle) if h_ <= m // 2 else r.cwert(np.full(r.n3, m - h_, np.int32), alle, F); SL.append((h_, (c.astype(np.int64) - int(e.lam)) * N))
    pruef = lambda qi: min(int((c - s.wert(qi, h_, alle)).min()) for h_, c in SL)
    qi, x0 = s.loese(q, N, G, pruef); print("Q gerundet gegen numerisch: groesste Abweichung", max(np.abs(s.wert(qi / N, h_, f) - s.wert(q, h_, f)).max() for h_ in range(m)), "groesster Eintrag", np.abs(qi).max(), "ggT", np.gcd.reduce(qi)); np.savez(aus, qi=qi, N=N, m=m)
