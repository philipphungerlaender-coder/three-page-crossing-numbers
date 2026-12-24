"""Fall 2, exakt: P = c' adj(G1) c + Rest, alles ganzzahlig. Schreibt exakt/fall2.pkl. Aufruf: q1.npz r rbits_rest ubits schwelle"""
from raum import *
import json, pickle, itertools
from fractions import Fraction as Fr
from flint import fmpz_mat, fmpz
start, r_, dbit, ub, schw = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5])
gj = json.load(open(os.path.join(HIER, "g64.json"))); un = json.load(open(os.path.join(HIER, "un64.json"))); E, D = gj["E"], gj["D"]; K = gj["K"]; G = [[int(x) for x in r] for r in gj["G"]]
z = np.load(start); P, u, T2, null = z["P"], z["u"], z["T2"], z["null"]; n = len(T2); nam = {name(int(s), sy.F): i for i, s in enumerate(T2)}
sig = [nam[k] for k in K]; uD = {**{nam[k]: Fr(x) * D for k, x in gj["u"].items()}, **{nam[k]: Fr(x) * D for k, x in un.items()}}; assert all(x.denominator == 1 for x in uD.values()); uD = {i: int(x) for i, x in uD.items()}
Ci = C[np.ix_(T2, T2)].astype(int); ft = nam["L0:00112"]; V = [114 * int(x) - 71 for x in Ci[:, ft]]; X = bilder[:, T2].astype(int)
def wert(s, l): return 2 * D * (114 * int(Ci[s, l]) - 71) + V[s] * uD[l] + uD[s] * V[l]      # vorgeschriebener Eintrag, Skala E
pos = {k: i for i, k in enumerate(K)}; m, z1, z3, ta = pos["L0:01112"], pos["L3:22102"], pos["L2:02100"], pos["L0:00112"]; cs = [pos[k] for k in ("L2:11022", "L2:21000", "L2:21002", "L2:21022")]; I = [i for i in range(13) if i not in (m, z1, z3)]
R2 = 2 ** r_; spez = sig + [nam[k] for k in un]; cx = {}                                      # cx[s][l], Skala E*2^r, fuer l in I
for a, s in enumerate(sig): cx[s] = {l: G[a][l] * R2 for l in range(13)}
for s in spez[13:]:
    J = [j for j in range(3) if null[s, X[j] > 0].all()]; ex = {}
    for j in J:
        assert sum(int(X[j][l]) * (114 * int(Ci[s, l]) - 71) for l in range(n)) == 0
        for l in range(13):
            if X[j][sig[l]]: ex[l] = wert(s, sig[l]) * R2
    for l in I:
        if l not in ex and l not in cs: ex[l] = int(round(P[s, sig[l]] * E * R2))
    if 1 not in J:                                                                            # Bedingung aus Bild 2 mit vorgeschriebenem Wert fuer m
        rhs = -(35 * ex[ta] + ex[m]); g = [int(round(P[s, sig[c]] * E * R2)) for c in cs]; best = None
        for d1, d2, d3 in itertools.product(range(-3, 4), repeat=3):
            q = rhs - 33 * (g[0] + d1) - 15 * (g[1] + d2) - 26 * (g[2] + d3)
            if q % 4 == 0:
                e = d1 * d1 + d2 * d2 + d3 * d3 + (q // 4 - g[3]) ** 2 / 16
                if best is None or e < best[0]: best = (e, (g[0] + d1, g[1] + d2, g[2] + d3, q // 4))
        for c, v in zip(cs, best[1]): ex[c] = v
    # abhaengige Typen: Kontrolle
    w = {**ex}; wm = -sum(int(X[1][sig[l]]) * ex[l] for l in range(13) if l != m and X[1][sig[l]]); assert m not in ex or ex[m] == wm; w[m] = wm
    for zz, j in ((z1, 0), (z3, 2)):
        wz = -sum(int(X[j][sig[l]]) * w[l] for l in range(13) if l != zz and X[j][sig[l]]); assert zz not in ex or ex[zz] == wz, (K[zz], ex.get(zz), wz); w[zz] = wz
    cx[s] = w
print("groesste Abweichung der exakten Werte von P:", max(abs(cx[s][l] / R2 / E - P[s, sig[l]]) for s in spez for l in range(13)))
G1 = fmpz_mat([[G[a][b] for b in I] for a in I]); L, Ut = G1.lll(transform=True, rep="gram"); 
if Ut * G1 * Ut.transpose() != L: Ut = Ut; print("Pruefe LLL-Konvention")
GL = Ut * G1 * Ut.transpose(); det = int(GL.det()); print("det bits", det.bit_length(), "Diagonale", [int(GL[i, i]) for i in range(10)], "min EW/E", np.linalg.eigvalsh(np.array([[int(GL[i, j]) for j in range(10)] for i in range(10)], float))[:3] / E)
U = [[int(Ut[i, j]) for j in range(10)] for i in range(10)]; Uf = np.array(U, float)
adj = GL.inv() * det; H = [[int(adj[i, j].p) if hasattr(adj[i, j], "p") else int(adj[i, j]) for j in range(10)] for i in range(10)]
# Merkmale (Seite, Luecke, Menge)
F = einseiten(T2); feat = [tuple(int(x) for x in np.flatnonzero(F[i])) for i in range(n)]; Fp = np.linalg.pinv(F, rcond=1e-10)
def reihen(typen):                                                                            # Reihenfolge mit je einem Merkmal, das kein frueherer Typ benutzt
    R = list(typen); aus = []
    while R:
        for s in R:
            fr = [f for f in feat[s] if not any(f in feat[q] for q in R if q != s)]
            if fr: aus.append((s, fr[0])); R.remove(s); break
        else: raise SystemExit("kein privates Merkmal")
    return aus[::-1]
def eichen(a):                                                                                # Seitenkonstanten je Luecke: gleiche Mitte auf allen Seiten
    a = a.reshape(3, 5, 32).copy(); ben = (F.sum(0) > 0).reshape(3, 5, 32)
    for g in range(5):
        mid = [(a[p, g][ben[p, g]].max() + a[p, g][ben[p, g]].min()) / 2 for p in range(3)]; q = sum(mid) / 3
        for p in range(3): a[p, g] += q - mid[p]
        for p in range(3): a[p, g][~ben[p, g]] = q
    return a.reshape(-1)
def runde(a, soll, ordn):
    A = [int(round(x)) for x in eichen(a)]
    for s, f in ordn: A[f] += soll[s] - sum(A[q] for q in feat[s])
    assert all(sum(A[q] for q in feat[s]) == soll[s] for s, _ in ordn); return A
ord34, ord13 = reihen(spez), reihen(sig); ben = F.sum(0) > 0; print("benutzte Einseitentypen", ben.sum())
cnum = P[:, [sig[l] for l in I]] * E * R2; cfn = []                                           # Funktionen c'_k = sum U_kl c_l
for k in range(10):
    soll = {s: sum(U[k][q] * cx[s][l] for q, l in enumerate(I)) for s in spez}; a = Fp @ (cnum @ Uf[k]); cfn.append(runde(a, soll, ord34))
cT = [[sum(A[q] for q in feat[i]) for A in cfn] for i in range(n)]; print("Rundungsfehler c'", max(abs(cT[i][k] - float(cnum[i] @ Uf[k])) for i in range(n) for k in range(10)), "Tabellenwerte bits", [max(abs(x) for x in A).bit_length() for A in cfn])
# Summe von Quadraten fuer H
Hf = np.array([[Fr(H[i][j]) for j in range(10)] for i in range(10)], dtype=object); bits = max(abs(x) for r in H for x in r).bit_length(); print("H bits", bits)
import mpmath as mp
mp.mp.prec = 400
def wurzel(H, rho): L = mp.cholesky(mp.matrix([[mp.mpf(H[i][j]) - (rho if i == j else 0) for j in range(10)] for i in range(10)])); return [[int(mp.nint(L[i, j])) for j in range(10)] for i in range(10)]
rho = 2 ** (bits // 2 + 5); W = wurzel(H, rho); Rst = [[H[i][j] - sum(W[i][k] * W[j][k] for k in range(10)) for j in range(10)] for i in range(10)]
sos = [(1, [W[i][k] for i in range(10)]) for k in range(10)]; dia = [Rst[i][i] for i in range(10)]
for i in range(10):
    for j in range(i):
        if Rst[i][j]: w = [0] * 10; w[i] = 1; w[j] = 1 if Rst[i][j] > 0 else -1; sos.append((abs(Rst[i][j]), w)); dia[i] -= abs(Rst[i][j]); dia[j] -= abs(Rst[i][j])
assert min(dia) > 0, dia
for i in range(10): w = [0] * 10; w[i] = 1; sos.append((dia[i], w))
assert all(sum(e * w[i] * w[j] for e, w in sos) == H[i][j] for i in range(10) for j in range(10)); print("Quadrate", len(sos))
fk = [(e, [sum(w[k] * cfn[k][q] for k in range(10)) for q in range(480)]) for e, w in sos]
Lam = E * det * R2 * R2; print("Skala Lambda bits", Lam.bit_length())
Pc = np.array([[float(Fr(x, 1)) for x in r] for r in cT]); GLi = np.linalg.inv(np.array([[int(GL[i, j]) for j in range(10)] for i in range(10)], float)); Pcn = Pc @ GLi @ Pc.T / (E * R2 * R2)
print("P_c auf Traegertypen", max(abs(Pcn[a, b] - G[i][j] / E) for i, a in enumerate(sig) for j, b in enumerate(sig)))
W0 = F[sig]; uu, ss, vh = np.linalg.svd(W0, full_matrices=True); B0 = orth(F @ vh[13:].T); Q = B0.T @ (P - Pcn) @ B0; w, q = np.linalg.eigh((Q + Q.T) / 2); print("Rest: Dimension", B0.shape[1], "EW", w[:3], w[-3:], "Anzahl ueber Schwelle", (w > schw).sum())
er = int(Fr(Lam, 4 ** dbit)); de = float(Fr(er, Lam)) ** 0.5; print("Restgewicht bits", er.bit_length(), "Raster", de)
rest = []; null13 = {s: 0 for s in sig}
for k in np.flatnonzero(w > schw)[::-1]:
    y = B0 @ q[:, k] * w[k] ** 0.5; y[sig] = 0; rest.append(runde(Fp @ (y / de), null13, ord13))
ZR = np.array([[sum(A[q] for q in feat[i]) for A in rest] for i in range(n)], dtype=np.int64); print("Restwerte max", np.abs(ZR).max(), "Rang", len(rest)); assert not ZR[sig].any()
PR = ZR @ ZR.T; assert np.abs(ZR.astype(float)).max() ** 2 * len(rest) < 2 ** 62
cTo = np.array(cT, dtype=object); PC = cTo @ np.array(H, dtype=object) @ cTo.T
ui = [int(round(float(x) * 2 ** ub)) for x in u]
for s, x in uD.items(): ui[s] = x * 2 ** (ub - 6)
assert Lam % (228 * 2 ** ub) == 0 and Lam % 114 == 0; kap = Lam // (228 * 2 ** ub); mu = Lam // 114
d = np.diag(Ci); vt = 2 * Ci <= d[:, None] + d[None, :]
Vo = np.array(V, dtype=object); uo = np.array(ui, dtype=object); N = mu * (114 * Ci.astype(object) - 71) + kap * (np.outer(Vo, uo) + np.outer(uo, Vo)) - PC - er * PR.astype(object)
fest = np.zeros((n, n), bool); fest[np.ix_(sig, sig)] = True
gl = [(a, b) for a in range(n) for b in range(n) if null[a, b]]; print("Nullpaare exakt 0:", all(N[a, b] == 0 for a, b in gl), len(gl))
neg = [(a, b) for a in range(n) for b in range(n) if vt[a, b] and N[a, b] < 0]; Nf = np.array([[float(Fr(int(x), Lam)) for x in r] for r in N]); print("negative vertraegliche Paare", len(neg), "kleinster positiver Wert (ohne Traegerpaare)", Nf[vt & ~null & ~fest].min(), "auf Traegerpaaren", min(Nf[a, b] for a in sig for b in sig if vt[a, b] and not null[a, b]))
pickle.dump(dict(Lam=Lam, E=E, det=det, mu=mu, kap=kap, ub=ub, u=ui, T2=T2.tolist(), fk=fk, er=er, rest=rest, H=H), open("fall2.pkl", "wb"))
