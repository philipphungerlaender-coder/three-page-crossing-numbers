"""Exaktes Zertifikat fuer Fall 2 als Lean-Datei; vorher unabhaengige exakte Pruefung im Lean-Format."""
import sys, pickle
from raum import *
from leanfn import *
d = pickle.load(open("fall2.pkl", "rb")); Lam, mu, kap, ub, u, T2 = (d[k] for k in ("Lam", "mu", "kap", "ub", "u", "T2")); m = 5
L = [(e, A) for e, A in d["fk"]] + [(d["er"], A) for A in d["rest"]]; Lt = []
for e, A in L:
    v = 1
    while not all(-2 ** v <= x < 2 ** v for x in A): v += 1
    Lt.append((e, v, [[[int(A[160 * p + 32 * g + S]) + 2 ** v for S in range(32)] for g in range(5)] for p in range(3)]))
u0 = 2 ** ub; w = ub + 1; um = 2 ** w; uv = [u0] * N
for i, x in zip(T2, u): assert 0 <= x + u0 < um; uv[i] = x + u0
Ci = C.astype(int); sd = np.diag(Ci); vd = Ci[:, t]; ct = int(Ci[t, t]); assert sd.max() < 16 and vd.max() < 16
pot = 3 ** np.arange(5); lit = []
for g in range(5):
    z = [0] * 243
    for i in np.flatnonzero(gq == g): z[int(Fq[i] @ pot)] = uv[i] + (int(vd[i]) << w) + (int(sd[i]) << (w + 4))
    lit.append(ziffern(z, w + 8))
M, lam = 114 * mu, 71 * mu + kap * (142 * um + 32 * 114 * u0 - 142 * u0); exm = kap * (2 * 114 * 16 * um + 2 * (71 * um + 16 * 114 * u0)); wt = sum(e * 4 ** v for e, v, _ in Lt); c = 6
while not (lam + 27 * wt <= 2 ** c and M * 25 + 12 * wt + exm < 2 ** c): c += 1
print("c", c, "Funktionen", len(Lt), "Summe e o^2 / Lambda", wt / Lam, "v", sorted({v for _, v, _ in Lt}))
# Pruefung im Lean-Format, alle Paare
sp = [gq * 32 + ((Fq == p) << np.arange(5)).sum(1) for p in range(3)]; ok = np.flatnonzero(2 * vd <= sd + ct); vt = 2 * Ci <= sd[:, None] + sd[None, :]; assert set(ok) == set(T2)
gr = np.array([[sum(tab[p][s // 32][s % 32] for p, s in enumerate((sp[0][i], sp[1][i], sp[2][i]))) - 3 * 2 ** v for i in ok] for e, v, tab in Lt if v > 25], dtype=object); eg = np.array([e for e, v, _ in Lt if v > 25], dtype=object)
kl = np.array([[sum(tab[p][s // 32][s % 32] for p, s in enumerate((sp[0][i], sp[1][i], sp[2][i]))) - 3 * 2 ** v for i in ok] for e, v, tab in Lt if v <= 25], dtype=np.int64); ek = [e for e, v, _ in Lt if v <= 25]
P = (gr.T * eg) @ gr
for e in set(ek): Z = kl[[i for i, x in enumerate(ek) if x == e]]; assert len(Z) * int(np.abs(Z).max()) ** 2 < 2 ** 62; P = P + e * (Z.T @ Z).astype(object)
U = np.array([uv[i] for i in ok], dtype=object); V = vd[ok].astype(object); one = 71 * (um - U) + 114 * u0 * (16 - V); ex = 114 * np.outer(V, U) + 114 * np.outer(U, V) + one[:, None] + one[None, :]
D = M * Ci[np.ix_(ok, ok)].astype(object) + kap * ex - lam - P; vo = vt[np.ix_(ok, ok)]; assert all(x >= 0 for x in D[vo]); print("alle", int(vo.sum()), "geordneten vertraeglichen Paare erfuellt; Gleichheit bei", sum(1 for x in D[vo] if x == 0))
if len(sys.argv) > 1:
    n1 = int(sys.argv[2]); teile = [Lt[i:i + n1] for i in range(0, len(Lt), n1)]; kopf = "import BookCrossing.Check.Side\n/-! Certificate for `m = 5` with the type 0|00112{}. -/\nnamespace BookCrossing.K5\nopen BookCrossing.Check\n"; ges = 0
    for k, T_ in enumerate(teile): s = kopf.format(f", part {k + 1}") + liste(f"Lt2_{k + 1}", T_) + "end BookCrossing.K5\n"; open(f"{sys.argv[1]}/Data2_{k + 1}.lean", "w").write(s); ges += len(s)
    s = "\n".join(f"import BookCrossing.K5.Data2_{k + 1}" for k in range(len(teile))) + "\n" + kopf.format("").split("\n", 1)[1] + "def Lt2 : List Fn := " + " ++ (".join(f"Lt2_{k + 1}" for k in range(len(teile))) + ")" * (len(teile) - 1) + f"\ndef C2 : Cert := ⟨5, {c}, {M}, {lam}, Lt2, []⟩\n/-- digits for every type: multiplier, crossings with the type 0|00112, self-crossings -/\ndef S2 : Side := ⟨{w}, fun g => [{', '.join(map(hex, lit))}].getD g 0, {kap}, 114, 71, {u0}, {ct}⟩\nend BookCrossing.K5\n"
    open(f"{sys.argv[1]}/Data2.lean", "w").write(s); print("Lean-Daten", (ges + len(s)) // 1000, "kB in", len(teile) + 1, "Dateien")
