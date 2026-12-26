"""Zertifikat fuer die Listen F(A) mit Spiegelsymmetrie und kleinem Rang: C - lam >= P, cmin - lam >= P_ss, P = e cl + Summe ga v v^T.
sigma: Luecke g -> -g, Seitenfunktion rueckwaerts gelesen, Seiten 0 und 2 vertauscht. Der Teil auf dem Traeger der Loesungen mit Q = 0 ist exakt, der Rest wird als L L^T mit gerundetem L angesetzt.
Aufruf: m name e(Bruch) D D2 abstand sekunden [Klassen]   Ergebnis C2s_m_name.pkl"""
import sys, pickle, time, os
import numpy as np, scipy.sparse as sp, clarabel
from fractions import Fraction as Fr
from math import lcm, gcd
from flint import fmpz_mat, fmpq_mat, fmpq
from c2 import sammeln, kern_ganz
fq = lambda a: Fr(int(a.p), int(a.q))
if __name__ == "__main__":
    m, name, e, D, D2, ab, sek = int(sys.argv[1]), sys.argv[2], Fr(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6]), float(sys.argv[7]); z = np.load(f"FE{m}_{name}.npz"); z = {q: z[q] for q in ("M", "L", "g", "f")}
    if os.environ.get("NUR"):                                                   # nur ein Teil der Zusatztypen: Grundliste und die genannten
        g0 = np.load(f"FE{m}_{name.rstrip('x')}.npz"); a0 = {str(x) for x in g0["L"]} | set(os.environ["NUR"].split(",")); w = np.array([str(x) in a0 for x in z["L"]]); z = dict(M=z["M"][np.ix_(w, w)], L=z["L"][w], g=z["g"][w], f=z["f"][w])
    z = z; M = z["M"].astype(int); L = [str(x) for x in z["L"]]; g = z["g"].astype(int); f = z["f"].astype(int); N = len(L); lam = m * (m - 3) // 18; cm = m * (m - 3) // 6; k3 = m // 3; kl = np.where(g % k3 == 0, g // k3, -1)
    for a in (sys.argv[8].split(",") if len(sys.argv) > 8 else []): x, y = a.split(":"); kl[np.array([l == x for l in L]) if "|" in x else g == int(x)] = int(y)
    assert kl.min() >= 0; cl = np.where(kl[:, None] == kl[None], 2, -1); idx = {(int(a), int(b)): i for i, (a, b) in enumerate(zip(g, f))}
    dg = [[(int(b) // 3 ** i) % 3 for i in range(m)] for b in f]; sg = np.array([idx[((m - int(g[i])) % m, sum((2 - dg[i][m - 1 - j]) * 3 ** j for j in range(m)))] for i in range(N)]); assert (sg[sg] == np.arange(N)).all() and (M[np.ix_(sg, sg)] == M).all() and (cl[np.ix_(sg, sg)] == cl).all()
    Z, qv, mn = sammeln(M, lam, cm, sek); assert mn == 0; S = {tuple(x) for x in Z} | {tuple(x[sg]) for x in Z}; Z = np.array(sorted(S)); sup = np.flatnonzero(Z.sum(0) > 0); non = np.setdiff1d(np.arange(N), sup); print(m, name, "N", N, "Loesungen", len(Z), "Traeger", len(sup), "feste Typen", int((sg == np.arange(N)).sum()))
    ker = kern_ganz(Z[:, sup]); r1 = len(ker); Vs = np.zeros((N, r1), int); Vs[sup] = ker.T
    # sigma auf dem Kern; ganzzahlige Basen der beiden Teile
    bl = []
    for s in (1, -1):
        W = Vs + s * Vs[sg]; rows = [list(map(int, c)) for c in W.T if np.abs(c).max() > 0]
        if rows: T = fmpz_mat(rows).hnf(); rows = [[int(T[i, j]) for j in range(N)] for i in range(T.nrows()) if any(int(T[i, j]) for j in range(N))]; T = fmpz_mat(rows).lll(); rows = [[int(T[i, j]) for j in range(N)] for i in range(T.nrows())]
        nr = len(rows)
        for y in non:
            if sg[y] == y:
                if s == 1: v = [0] * N; v[y] = 1; rows.append(v)
            elif y < sg[y]: v = [0] * N; v[y] = 1; v[sg[y]] = s; rows.append(v)
        bl.append((np.array(rows, int).reshape(-1, N).T, nr))
    dim = [b[0].shape[1] for b in bl]; print("Bloecke", dim, "davon Traegerteil", [b[1] for b in bl])
    B = M - lam; B[np.arange(N), np.arange(N)] = cm - lam; fo = np.zeros((N, N), bool)
    for x in Z: s_ = np.flatnonzero(x); fo[np.ix_(s_, s_)] = True
    F1 = Z @ (M - lam)
    for k, x in enumerate(Z): s_ = np.flatnonzero(x); w = np.flatnonzero((F1[k] == 0) & (x == 0)); fo[np.ix_(w, s_)] = True; fo[np.ix_(s_, w)] = True
    for i in range(N): fo[i, i] = Z[:, i].max() > 0
    iu = [(b, i, j) for b in (0, 1) for j in range(dim[b]) for i in range(j + 1)]; pos = {p: k for k, p in enumerate(iu)}; nv = len(iu); s2 = np.sqrt(2); nz = [[np.flatnonzero(b[0][i]) for i in range(N)] for b in bl]
    def zeile(i, j):
        a = {}
        for b in (0, 1):
            V = bl[b][0]
            for p in nz[b][i]:
                for q in nz[b][j]: key = pos[b, min(p, q), max(p, q)]; a[key] = a.get(key, 0) + int(V[i, p] * V[j, q])
        return {k: v for k, v in a.items() if v}
    tr = np.zeros(N, bool); tr[sup] = True; GL, UG = [], []
    for i in range(N):
        for j in range(i, N):
            a, b = sorted((sg[i], sg[j]))
            if (a, b) < (i, j): continue
            (GL if fo[i, j] else UG).append((zeile(i, j), Fr(int(B[i, j])) - e * int(cl[i, j]), 0.0 if tr[i] and tr[j] else ab))
    # die Form ohne e*cl ist psd: P - e cl = V G V^T
    sk = np.array([1.0 if i == j else 1 / s2 for _, i, j in iu]); R, C_, X, b_ = [], [], [], []
    import scipy.linalg as sla
    Ge = np.zeros((nv, len(GL)))
    for i, (a, c, _) in enumerate(GL):
        for k, v in a.items(): Ge[k, i] = v * sk[k]
    _, r_, pv = sla.qr(Ge, mode="economic", pivoting=True); rg = int((np.abs(np.diag(r_)) > 1e-9 * abs(r_[0, 0])).sum()); GU = [GL[i] for i in sorted(pv[:rg])]; print("unabhaengige Gleichungen", rg)
    for a, c, u in GU + UG:
        for k, v in a.items(): R.append(len(b_)); C_.append(k); X.append(v * sk[k])
        b_.append(float(c) - u)
    A = sp.vstack([sp.csc_matrix((X, (R, C_)), shape=(len(b_), nv)), -sp.identity(nv, format="csc")]).tocsc(); q = np.zeros(nv)
    for b in (0, 1):
        for j in range(bl[b][1], dim[b]): q[pos[b, j, j]] = 1.0                       # Spur des Restteils
    st = clarabel.DefaultSettings(); st.verbose = os.environ.get("LAUT") == "1"; st.max_iter = 200; st.max_threads = 1; t0 = time.time(); sol = clarabel.DefaultSolver(sp.csc_matrix((nv, nv)), q, A, np.concatenate([b_, np.zeros(nv)]), [clarabel.ZeroConeT(len(GU)), clarabel.NonnegativeConeT(len(UG))] + [clarabel.PSDTriangleConeT(d) for d in dim if d], st).solve(); print(sol.status, "Wert", sol.obj_val, "Gleichungen", len(GL), "Ungleichungen", len(UG), "Variablen", nv, round(time.time() - t0), "s", flush=True); gn = np.array(sol.x) * sk; np.savez(f"c2s_{m}_{name}.npz", gn=gn)
    # Gleichungen exakt; freie Eintraege im Traegerteil auf Nenner D gerundet
    n1 = len(iu); aug = fmpq_mat(len(GL), n1 + 1); 
    for i, (a, c, _) in enumerate(GL):
        for k, v in a.items(): aug[i, k] = fmpq(v)
        aug[i, n1] = fmpq(c.numerator, c.denominator)
    rr, rk = aug.rref(); piv = [next(j for j in range(n1 + 1) if rr[i, j] != 0) for i in range(rk)]; assert n1 not in piv, "unloesbar"; ge = [None] * n1; ps = set(piv)
    for j in range(n1):
        if j not in ps: ge[j] = Fr(round(gn[j] * D), D)
    for i, j in enumerate(piv): ge[j] = fq(rr[i, n1]) - sum(fq(rr[i, l]) * ge[l] for l in range(n1) if l not in ps and rr[i, l] != 0)
    print("Rang", rk, "groesste Aenderung", max(abs(float(a) - b) for a, b in zip(ge, gn)))
    aus = []
    for b in (0, 1):
        V, r1 = bl[b]; n = dim[b]
        if not n: continue
        A_ = [[None] * n for _ in range(n)]; Dn = np.zeros((n, n))
        for i in range(n):
            for j in range(i, n): k = pos[b, i, j]; A_[i][j] = A_[j][i] = ge[k]; Dn[i, j] = Dn[j, i] = gn[k] - float(ge[k])
        T = []
        for _ in range(r1):
            k = max(range(r1), key=lambda i: A_[i][i]); d = A_[k][k]
            if d == 0: break
            assert d > 0, "Traegerteil nicht psd"; w = [A_[i][k] / d for i in range(n)]; T.append((d, w))
            for i in range(n):
                if w[i] != 0:
                    for j in range(n): A_[i][j] -= d * w[i] * w[j]
        assert all(A_[i][j] == 0 for i in range(r1) for j in range(n)), "Traegerteil"
        S = np.array([[float(A_[i][j]) for j in range(r1, n)] for i in range(r1, n)]).reshape(n - r1, n - r1) + Dn[r1:, r1:]; ew, Q = np.linalg.eigh(S) if n > r1 else (np.zeros(0), np.zeros((0, 0))); gr = ew > float(os.environ.get("WEG", "0.01")); print("Block", b, "exakte Schritte", len(T), "Eigenwerte des Rests", np.round(ew[::-1][:int(gr.sum()) + 3], 3))
        for d, w in T: aus.append((d, [sum(Fr(int(V[i, p])) * w[p] for p in np.flatnonzero(V[i])) for i in range(N)]))
        Lf = Q[:, gr] * np.sqrt(ew[gr]); 
        if Lf.shape[1]:
            # moeglichst viele Nullen: Zeilenstufenform ueber QR mit Zeilenwahl
            import scipy.linalg as sl; q_, r_, pv = sl.qr(Lf.T, pivoting=True); Lz = np.zeros_like(Lf); Lz[pv] = r_[:Lf.shape[1]].T; Lz = np.rint(Lz * D2).astype(int)
            for k in range(Lz.shape[1]):
                w = [0] * n
                for i in range(n - r1): w[r1 + i] = int(Lz[i, k])
                aus.append((Fr(1, D2 * D2), [Fr(sum(int(V[i, p]) * w[p] for p in np.flatnonzero(V[i]))) for i in range(N)]))
    fk = []
    for d, w in aus: q_ = lcm(*[a.denominator for a in w]); v = [int(a * q_) for a in w]; t_ = gcd(*v) or 1; v = [a // t_ for a in v]; fk.append((d * Fr(t_ * t_, q_ * q_), v))
    E = lcm(*[d.denominator for d, _ in fk], e.denominator); ga = [int(d * E) for d, _ in fk]; vs = [v for _, v in fk]; Q = np.zeros((N, N), dtype=object)
    for a, v in zip(ga, vs): v = np.array(v, dtype=object); Q = Q + a * np.outer(v, v)
    Q = Q + int(e * E) * cl.astype(object); sl_ = E * B.astype(object) - Q; mi = min(int(x) for x in sl_.reshape(-1)); print("kleinster Schlupf", mi / E, "E", E, E.bit_length(), "bit, groesste Zahl", max(abs(a) for v in vs for a in v), "groesstes Gewicht", max(ga), "Funktionen", len(ga), "Nullen", round(sum(a == 0 for v in vs for a in v) / (N * len(vs)), 3)); assert mi >= 0
    pickle.dump(dict(m=m, name=name, L=L, g=g, f=f, kl=kl, E=E, e=int(e * E), ga=ga, vs=vs), open(f"C2s_{m}_{name}.pkl", "wb"))
