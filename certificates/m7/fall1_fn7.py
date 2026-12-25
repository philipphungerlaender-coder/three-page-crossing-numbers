"""K_{7,n}, Fall 1 (ohne die Bahn von 2|2001112): Merkmale aus eins_schnell.py runden, exakte Pruefung aller Paare in 64-Bit-Zahlen, Lean-Datei.
Aufruf: datei v mb [Data1.lean]"""
import os, sys
HIER = os.path.dirname(os.path.abspath(__file__)); CODE = os.path.join(HIER, ".."); sys.path[:0] = [HIER, CODE, os.path.join(HIER, "..", "m5")]
import pickle, time
import numpy as np
from merkmale_sym import Zerleger
from leanfn import *
datei, v, mb = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); aus = sys.argv[4] if len(sys.argv) > 4 else None; m = 7; t0 = time.time(); num, den = 1581, 982
z = np.load(datei, allow_pickle=True); P0 = z["P"].astype(float); reps, gewicht, C0r, BU, dims = pickle.load(open("basis7.pkl", "rb")); w = gewicht.astype(float)[:, None]; N = P0.shape[1]; nf = 3 ** m
F = np.array([[(i // 3 ** (m - 1 - j)) % 3 for j in range(m)] for i in range(nf)]); FF = F[np.arange(N) % nf]; g = np.arange(N) // nf; ze = Zerleger(FF, g, m); feat = []; it = iter(BU)
import itertools
pot = 3 ** np.arange(m - 1, -1, -1); klein = np.arange(N)
for r in range(m):
    for s_ in (0, 1):
        f, g2 = (FF[:, ::-1], (m - g) % m) if s_ else (FF, g); f, g2 = np.roll(f, r, 1), (g2 + r) % m
        for pi in itertools.permutations(range(3)): klein = np.minimum(klein, g2 * nf + np.array(pi)[f] @ pot)
O = np.zeros(N, bool)
for s_ in z["raus"]: a, b = str(s_).split(":"); O |= klein == klein[int(a) * nf + int(b, 3)]
print("Bahn", int(O.sum()), "lam", float(z["lam"]))
for nr, (d, voll, eins) in enumerate(dims):
    if eins == 0: continue
    d2, B, Br = next(it); assert d2 == d; s3 = nr % 3; dd = d // (2 if s3 == 2 else 1)
    M = sum((br.astype(float) * w).T @ (P0 @ b.astype(float)) for b, br in zip(B, Br)) / d; M = (M + M.T) / 2; e, Q = np.linalg.eigh(M)
    for q in np.flatnonzero(e > 1e-3)[::-1]:
        for a in range(dd):
            V = (B[a] if s3 == 0 else B[2 * a]).astype(float) @ Q[:, q]; f, r = ze.T(V) if s3 == 0 else ze.S(V); assert r < 1e-3, (nr, s3, q, a, r); feat.append(("T" if s3 == 0 else "S", e[q], f))
print("Merkmale", sum(x[0] == "T" for x in feat), "T", sum(x[0] == "S" for x in feat), "S", round(time.time() - t0), "s", flush=True)
sp = ze.sp; o = 2 ** v; mu = 2 ** mb; Lt, Ls = [], []; ben = np.zeros(m * 2 ** m, bool)
for s in sp: ben[s] = True
for art, l, f in feat:
    f = np.array(f, float)
    if art == "S":
        for gg in range(m): b = f[gg * 128:(gg + 1) * 128]; b -= (b.max() + b.min()) / 2
    f[~ben] = 0; s = (o - 1) / np.abs(f).max(); ww = mu * den * l * (1 if art == "T" else 2 / 3); e = max(1, int(round(ww / s ** 2))); s = (ww / e) ** 0.5; a = np.clip(np.rint(f * s), -o, o - 1).astype(np.int64); (Lt if art == "T" else Ls).append((e, a))
wt, ws = (sum(e for e, _ in L) * o * o for L in (Lt, Ls)); MM, ll = den * mu, num * mu; c = 1
while not (ll + 27 * wt + 24 * ws <= 2 ** c and MM * m * m + 12 * (wt + ws) < 2 ** c): c += 1
print("c", c, "Gewichte", min(e for e, _ in Lt + Ls), max(e for e, _ in Lt + Ls)); assert c < 62
A = [sum(a[s] for s in sp) for e, a in Lt]; E = [e for e, a in Lt]
for e, a in Ls: x = [a[s] for s in sp]; A += [x[p] - x[q] for p, q in ((0, 1), (0, 2), (1, 2))]; E += [e] * 3
A = np.array(A, dtype=np.int64); E = np.array(E, dtype=np.int64); assert (np.abs(A).max(1).astype(float) ** 2 * E).sum() < 2 ** 62; AE = A * E[:, None]; print("Matrix", A.shape, flush=True)
def Kk(gg, h, i, j): return (i < j < gg) if i < gg else ((h <= i) != (gg <= j < i)) and i != j
ind = [(F == p).astype(np.float64) for p in range(3)]; mn = None; paare = 0; frei = ~O
for gg in range(m):
    for h in range(gg, m):
        KK = np.array([[Kk(gg, h, i, j) for j in range(m)] for i in range(m)], float); cnt = np.rint(sum(ind[p] @ KK @ ind[p].T for p in range(3))).astype(np.int64); D = np.zeros((nf, nf), np.int64)
        a1, a2 = AE[:, gg * nf:(gg + 1) * nf], A[:, h * nf:(h + 1) * nf]
        # Matrixprodukt in ganzen Zahlen ueber zwei Gleitkommahaelften
        hi, lo = a1 >> 20, a1 & (2 ** 20 - 1); assert np.abs(hi).max() * float(np.abs(a2).max()) * len(E) < 2 ** 52 and 2 ** 20 * float(np.abs(a2).max()) * len(E) < 2 ** 52
        PP = (np.rint(hi.astype(float).T @ a2.astype(float)).astype(np.int64) << 20) + np.rint(lo.astype(float).T @ a2.astype(float)).astype(np.int64)
        D = mu * (den * cnt - num) - PP; D = D[np.ix_(frei[gg * nf:(gg + 1) * nf], frei[h * nf:(h + 1) * nf])]; paare += D.size; k = int(D.min()); mn = k if mn is None else min(mn, k)
print("Paare", paare, "kleinster Wert", mn, "in Einheiten einer Kreuzung", mn / MM, round(time.time() - t0), "s", flush=True)
if aus:
    assert mn >= 0; tab = lambda a: [[[int(a[gg * 128 + S]) + o for S in range(128)] for gg in range(m)]]; p3 = 3 ** np.arange(m); idx = (FF @ p3).astype(int); Ol = []
    for gg in range(m):
        wz = [0] * nf
        for i in np.flatnonzero(g == gg): wz[idx[i]] = int(O[i])
        Ol.append(ziffern(wz, 1))
    s = "import BookCrossing.Check.Certificate\n/-! Certificate for `m = 7` without types from the orbit of the type 2|2001112. -/\nnamespace BookCrossing.K7\nopen BookCrossing.Check\n" + liste("Lt1", [(e, v, tab(a)) for e, a in Lt]) + liste("Ls1", [(e, v, tab(a)) for e, a in Ls])
    s += f"def C1 : Cert := ⟨7, {c}, {MM}, {ll}, Lt1, Ls1⟩\n/-- the orbit: one bit for every page function -/\ndef O7 : Nat → Nat := fun g => [{', '.join(map(hex, Ol))}].getD g 0\nend BookCrossing.K7\n"
    open(aus, "w").write(s); print("Lean-Datei", len(s) // 1000, "kB")
