"""K_{7,n}, Fall 2: ganzzahliges Zertifikat (x.pkl) als Lean-Dateien, vorher unabhaengige exakte Pruefung im Lean-Format. Aufruf: x.pkl ordner anzahl_je_datei"""
import os, sys
HIER = os.path.dirname(os.path.abspath(__file__)); CODE = os.path.join(HIER, ".."); sys.path[:0] = [HIER, CODE, os.path.join(HIER, "..", "m5")]
import pickle
from basis import *
from leanfn import *
d = pickle.load(open(sys.argv[1], "rb")); ordner, n1 = sys.argv[2], int(sys.argv[3]); Lam, ub, kap, U, S_, ben = (d[k] for k in ("Lam", "ub", "kap", "U", "S_", "ben")); t = d["t"]; m = 7; u0 = 2 ** ub; w = ub + 1; um = 2 ** w
sd = np.rint(selbst).astype(int); vd = np.rint(kosten([t], range(N))[0]).astype(int); ct = int(sd[t]); assert sd.max() < 32 and vd.max() < 32 and Lam == kap * 982 * um; print("groesste Selbstkreuzung", sd.max(), "groesstes C(t, .)", vd.max(), "C(t,t)", ct)
Lt = []
for e, tb in d["sq"]:
    A = [0] * 2688
    for q, x in zip(ben, tb): A[int(q)] = int(x)
    v = 1
    while not all(-2 ** v <= x < 2 ** v for x in A): v += 1
    Lt.append((e, v, [[[A[896 * p + 128 * g + S] + 2 ** v for S in range(128)] for g in range(7)] for p in range(3)]))
uv = [u0] * N
for i, x in zip(S_, U): assert 0 <= x + u0 < um; uv[i] = int(x) + u0
p3 = 3 ** np.arange(m); lit = []
for g in range(7):
    z = [0] * nf
    for i in np.flatnonzero(gq == g): z[int(FF[i].astype(int) @ p3)] = uv[i] + (int(vd[i]) << w) + (int(sd[i]) << (w + 5))
    lit.append(ziffern(z, w + 10))
K0 = 2 * 1581 * um - 2 * 1581 * u0 + 64 * 982 * u0; mu = kap * um; M, lam = 982 * mu, 1581 * mu + kap * K0; exm = kap * (2 * 982 * 32 * um + 2 * (1581 * um + 32 * 982 * u0)); wt = sum(e * 4 ** v for e, v, _ in Lt); c = 8
while not (lam + 27 * wt <= 2 ** c and M * 49 + 12 * wt + exm < 2 ** c): c += 1
print("c", c, "Funktionen", len(Lt), "K0", K0, "v", sorted({v for _, v, _ in Lt}), "kleinstes u", min(uv) - u0, "groesstes", max(uv) - u0, "Bits der Tabellen gesamt", sum(2688 * (v + 1) for _, v, _ in Lt) // 8000, "kB")
# Pruefung im Lean-Format: alle vertraeglichen Paare (Uebersetzung in 64 Bit, zeilenweise)
sp = [896 * 0 + gq * 128 + ((FF == p) << np.arange(7)).sum(1) for p in range(3)]; ok = np.flatnonzero(2 * vd <= sd + ct); assert set(ok.tolist()) == set(int(x) for x in S_); Z = np.array([[0] * len(ok)] * len(Lt), dtype=np.int64)
for k, (e, v, tab) in enumerate(Lt):
    tb = np.array(tab, dtype=np.int64).reshape(3, -1); Z[k] = sum(tb[p][sp[p][ok]] for p in range(3)) - 3 * 2 ** v
E = np.array([e for e, _, _ in Lt], dtype=np.int64); uu = np.array([uv[i] for i in ok], dtype=np.int64); V = vd[ok].astype(np.int64); one = 1581 * (um - uu) + 982 * u0 * (32 - V); so = sd[ok]; ges = nul = neg = 0; assert c < 62
for a in range(0, len(ok), 500):
    b = min(len(ok), a + 500); Cb = np.rint(kosten(ok[a:b], ok)).astype(np.int64); vt = 2 * Cb <= so[a:b, None] + so[None, :]; X = (Z[:, a:b] * E[:, None]).T.astype(float); PP = np.zeros((b - a, len(ok)), np.int64)
    for k0 in range(0, len(Lt), 8): PP += np.rint((Z[k0:k0 + 8, a:b] * E[k0:k0 + 8, None]).T.astype(float) @ Z[k0:k0 + 8].astype(float)).astype(np.int64)
    ex = 982 * (V[a:b, None] * uu[None, :] + uu[a:b, None] * V[None, :]) + one[a:b, None] + one[None, :]; D = M * Cb + kap * ex - lam - PP; ges += int(vt.sum()); nul += int((D[vt] == 0).sum()); neg += int((D[vt] < 0).sum())
print("geordnete vertraegliche Paare", ges, "negativ", neg, "Gleichheit", nul); assert neg == 0
teile = [Lt[i:i + n1] for i in range(0, len(Lt), n1)]; kopf = "import BookCrossing.Check.Wide\n/-! Certificate for `m = 7` with the type 2|2001112{}. -/\nnamespace BookCrossing.K7\nopen BookCrossing.Check\n"; ges = 0
for k, T_ in enumerate(teile): s = kopf.format(f", part {k + 1}") + liste(f"Lt2_{k + 1}", T_) + "end BookCrossing.K7\n"; open(f"{ordner}/Data2_{k + 1}.lean", "w").write(s); ges += len(s)
s = "\n".join(f"import BookCrossing.K7.Data2_{k + 1}" for k in range(len(teile))) + "\n" + kopf.format("").split("\n", 1)[1] + "def Lt2 : List Fn := " + " ++ (".join(f"Lt2_{k + 1}" for k in range(len(teile))) + ")" * (len(teile) - 1) + f"\ndef C2 : Cert := ⟨7, {c}, {M}, {lam}, Lt2, []⟩\n/-- digits for every type: multiplier, crossings with the type 2|2001112, self-crossings -/\ndef S2 : Wide := ⟨{w}, fun g => [{', '.join(map(hex, lit))}].getD g 0, {kap}, 982, 1581, {u0}, {ct}⟩\nend BookCrossing.K7\n"
open(f"{ordner}/Data2.lean", "w").write(s); print("Lean-Daten", (ges + len(s)) // 1000, "kB in", len(teile) + 1, "Dateien")
