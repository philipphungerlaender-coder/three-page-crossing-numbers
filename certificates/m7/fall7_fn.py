"""K_{7,n}: Merkmale aus r158.npz, ganzzahlig im Fn-Format, Pruefung (Gleitkomma doppelt genau) ueber alle Paare, Lean-Datei. Aufruf: datei v mb [ausgabe]"""
import os, sys
HIER = os.path.dirname(os.path.abspath(__file__)); CODE = os.path.join(HIER, ".."); sys.path[:0] = [HIER, CODE, os.path.join(HIER, "..", "m5")]
import sys, pickle, time
import numpy as np

from merkmale_sym import Zerleger, einseiten_index
from leanfn import *
datei, v, mb = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); aus = sys.argv[4] if len(sys.argv) > 4 else None; m = 7; k = 3; t0 = time.time()
z = np.load(datei); P0 = z["P"].astype(float); lam = float(z["lam"]); num, den = {1.58: (79, 50), 1.56: (39, 25)}[round(lam, 4)]
reps, gewicht, C0r, BU, dims = pickle.load(open("basis7.pkl", "rb")); w = gewicht.astype(float)[:, None]; N = P0.shape[1]; nf = 3 ** m
F = np.array([[(i // 3 ** (m - 1 - j)) % 3 for j in range(m)] for i in range(nf)])                # Reihenfolge wird unten geprueft
E = None
import typen
try: F = np.asarray(typen.typenliste(m, k)) if hasattr(typen, "typenliste") else F
except Exception: pass
FF = F[np.arange(N) % nf]; g = np.arange(N) // nf; ze = Zerleger(FF, g, m); feat = []; it = iter(BU)
for nr, (d, voll, eins) in enumerate(dims):
    if eins == 0: continue
    d2, B, Br = next(it); assert d2 == d; s3 = nr % 3; dd = d // (2 if s3 == 2 else 1)
    M = sum((br.astype(float) * w).T @ (P0 @ b.astype(float)) for b, br in zip(B, Br)) / d; M = (M + M.T) / 2; e, Q = np.linalg.eigh(M)
    for q in np.flatnonzero(e > 1e-3)[::-1]:
        for a in range(dd):
            V = (B[a] if s3 == 0 else B[2 * a]).astype(float) @ Q[:, q]; f, r = ze.T(V) if s3 == 0 else ze.S(V); assert r < 1e-4, (nr, s3, q, a, r)
            feat.append(("T" if s3 == 0 else "S", e[q], f))
print("Merkmale", sum(x[0] == "T" for x in feat), "T", sum(x[0] == "S" for x in feat), "S", round(time.time() - t0), "s", flush=True)
sp = ze.sp; o = 2 ** v; mu = 2 ** mb; Lt, Ls = [], []; ben = np.zeros(m * 2 ** m, bool)
for s in sp: ben[s] = True
for art, l, f in feat:
    f = np.array(f, float)
    if art == "S":
        for gg in range(m): b = f[gg * 128:(gg + 1) * 128]; b -= (b.max() + b.min()) / 2
    f[~ben] = 0; s = (o - 1) / np.abs(f).max(); ww = mu * den * l * (1 if art == "T" else 2 / 3); e = int(round(ww / s ** 2)); s = (ww / e) ** 0.5; a = np.clip(np.rint(f * s), -o, o - 1).astype(np.int64)
    (Lt if art == "T" else Ls).append((e, a))
wt, ws = (sum(e for e, _ in L) * o * o for L in (Lt, Ls)); MM, ll = den * mu, num * mu; c = 1
while not (ll + 27 * wt + 24 * ws <= 2 ** c and MM * m * m + 12 * (wt + ws) < 2 ** c): c += 1
print("c", c, "Gewichte", min(e for e, _ in Lt + Ls), max(e for e, _ in Lt + Ls))
# Werte
Z = [np.sqrt(e / MM) * sum(a[s] for s in sp) for e, a in Lt]
for e, a in Ls:
    x = [a[s] for s in sp]; Z += [np.sqrt(e / MM) * (x[p] - x[q]) for p, q in ((0, 1), (0, 2), (1, 2))]
Z = np.array(Z, float); print("Matrix", Z.shape, flush=True)
def Kk(gg, h, i, j): return (i < j < gg) if i < gg else ((h <= i) != (gg <= j < i)) and i != j
ind = [(FF[:nf] == p).astype(float) for p in range(3)]; mn = 1e9
for gg in range(m):
    for h in range(gg, m):
        KK = np.array([[Kk(gg, h, i, j) for j in range(m)] for i in range(m)], float); cnt = sum(ind[p] @ KK @ ind[p].T for p in range(3))
        D = cnt - num / den - Z[:, gg * nf:(gg + 1) * nf].T @ Z[:, h * nf:(h + 1) * nf]; mn = min(mn, D.min())
print("kleinster Wert (Einheit eine Kreuzung)", mn, round(time.time() - t0), "s", flush=True)
if aus:
    assert mn > 0
    tab = lambda a: [[[int(a[gg * 128 + S]) + o for S in range(128)] for gg in range(m)]]
    s = "import BookCrossing.Check.Certificate\n/-! Certificate for `m = 7`. -/\nnamespace BookCrossing.K7\nopen BookCrossing.Check\n" + liste("Lt7", [(e, v, tab(a)) for e, a in Lt]) + liste("Ls7", [(e, v, tab(a)) for e, a in Ls]) + f"def C7 : Cert := ⟨7, {c}, {MM}, {ll}, Lt7, Ls7⟩\nend BookCrossing.K7\n"
    open(aus, "w").write(s); print("Lean-Datei", len(s) // 1000, "kB")
