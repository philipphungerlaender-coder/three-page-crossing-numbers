"""Kurze Listen: fuer jede Wurzel ein Binaerbaum von Faellen, in jedem Blatt ein lokales Zertifikat in ganzen Zahlen.
Eine Verzweigung unterscheidet, ob hoechstens k oder mindestens k + 1 Elemente der Liste in einer Menge A von Typen liegen (k = 0: im ersten Fall fallen die Typen aus A weg). Die Mengen kommen aus den Momenten der Multiplikatoren:
alle Typen eines Abstands, Gruppen aehnlicher Typen in einem Abstand, oder Mengen {s: C(r, s) >= t}. Verzweigt wird, wenn der Loeser nach kurzer Zeit kein Zertifikat gefunden hat und es eine geeignete Menge gibt.
Aufruf: python3 baum.py r.pkl n ziel.pkl [Wurzeln, z. B. 21110000,22111100]      (r.pkl von "zert.py runde")
Umgebung: RANG (8), T0 (2 Sekunden bis zur ersten Pruefung), T1 (60), SAAT (0), RAND (1.2e-4), PLUS (0.003), VON und BIS (Laenge der Listen), SCHON (Dateien mit Loesungen, die nicht noch einmal gesucht werden)."""
import os, pickle, sys, time
import numpy as np
from zert import *
from loeser import Loeser
E = lambda a, d: type(d)(os.environ.get(a, d))
def teil(r, typ):
    """Teil des Clusters der Wurzel (0, r), zu dem der Typ gehoert, oder -1"""
    d, c = divmod(int(typ), n3); a, b = OPT.get(int(r)), OPT.get(c); return -1 if a is None or b is None or a[1] != b[1] or (a[0] + d) % m != b[0] else b[2]
def problem(Z, n, r):
    """Faelle (p, Liste der Typen, Schlupf, ausgeschlossene Typen) fuer die Wurzel r, nach Abstand geordnet; p: Teil des Clusters der Wurzel, der in der Liste fehlt (3: die Wurzel gehoert zu keinem Cluster)"""
    s = Z["st"][n]; i = int(np.searchsorted(Z["R"], r)); S = s["a"] * Z["T"][i] - Z["u"] * Z["QS"][i][None] - s["a"] * s["l0"]; d, j = np.nonzero(S < s["a"] * (s["l1"] - s["l0"])); L = d * n3 + Z["Dc"][j]; w = S[d, j]
    if int(r) not in OPT: return [(3, L, w, L[:0])]
    t = np.array([teil(r, y) for y in L]); return [(p, L[t != p], w[t != p], L[t == p]) for p in range(3) if p != OPT[int(r)][2]]
def ganz(C, C0, sl, n, W, B, q, KS, tb):
    """rundet eine Loesung auf ganze Zahlen (Massstab K = KS^2, Schlupf der Wurzel mit tb Bits) und prueft sie exakt; None, wenn eine Ungleichung verletzt ist"""
    N = len(C); K = KS * KS; n1 = n - 1; X = np.rint(q.U * KS).astype(np.int64); a0 = [int(z) for z in np.rint(q.u0 * KS)]; Nu = max(1, -(-int(sl.max()) // (2 ** tb - 1))); tau = sl // Nu; g = q.g[0]; kk = int(max(0, np.floor(g * g * K * Nu * n / W))) if W > 0 else 0; co = [(1, X[:, i], a0[i], a0[i]) for i in range(X.shape[1])]
    for a, k, p in zip(q.A, q.k, q.p):
        ge = int(round(p * p * K))
        if ge > 0: co.append((ge, np.rint(a).astype(np.int64), -int(k), -int(k) - 1))
    F = np.zeros((N, N), np.int64); li = np.zeros(N, np.int64); Gab = 0; pr = []; La = q.mu ** 2
    for ge, x, a, b in co: F += ge * np.outer(x, x); li += ge * (a + b) * x; Gab += ge * a * b
    for l in range(q.PA.shape[1]): a = q.PA[:, l].astype(np.int64); la = np.floor(La[:, l] * K).astype(np.int64); la[la < K // 2 ** 12] = 0; F += np.outer(a, la) + np.outer(la, a); li -= 2 * int(q.Pk[l]) * la; pr.append((a.tolist(), la.tolist(), int(q.Pk[l])))
    Bc = (2 * kk * W + n * Nu * (2 * K * B + Gab)) // (n * Nu * n1) + 1; z = np.diag(F) + li + Bc - 2 * K * C0 - 2 * kk * tau; h = -((-z) // (2 * (n1 - 1))); mi = int((K * C - F - h[:, None] - h[None]).min())
    if mi < 0: return None
    assert 2 * kk * W + n * Nu * (2 * K * B + Gab) < n * Nu * Bc * n1 and (F.diagonal() + li + Bc <= 2 * (n1 - 1) * h + 2 * K * C0 + 2 * kk * tau).all()
    return dict(mi=mi / K, N=N, K=K, k=kk, Nu=Nu, tau=tau, B=Bc, h=h, co=[(ge, x.tolist(), a, b) for ge, x, a, b in co], n1=n1, pr=pr)
def mengen(C, d, X, x, B):
    """Kandidaten zum Verzweigen, die besten zuerst: (Mass, Beschreibung, Anzeiger, Lage, Streuung, k)"""
    Q = X + np.diag(x); aus = []; ges = set()
    def dazu(art, a, bonus):
        key = a.tobytes()
        if key in ges or not a.any(): return
        ges.add(key); f = a.astype(float); l = float(f @ x)
        if l < 0.15: return
        m2 = float(f @ Q @ f); c = m2 / l; p1 = min(1.0, l / c); aus.append((min(p1, 1 - p1) * min(1.0, max(0.0, (c - 1) / 3)) * bonus, art, a, round(p1, 3), round(c, 2), 0)); fr = l - np.floor(l + 1e-9); var = max(m2 - l * l, 0.0)
        if l > 1: aus.append((max(0.0, min(fr, 1 - fr) - 0.08) * max(0.0, 1 - var / 3) * bonus * 0.9, art, a, round(l, 3), round(var, 2), int(np.floor(l + 1e-9))))
    for e in range(m): dazu(("d", e), d == e, 1.15)
    for i in np.argsort(-x)[:30]:
        if x[i] < 0.1: break
        for t in (1, 2): a = (d == d[i]) & (C[i] <= C[i, i] + t); dazu(("c", int(i), t), a, 1.0); dazu(("cn", int(i), t), (d == d[i]) & ~a, 1.0)
    for j, a in enumerate(B):
        a = np.asarray(a) > 0
        if not a.any() or len(np.unique(d[a])) == 1:
            if a.sum() == 1: dazu(("c", int(np.flatnonzero(a)[0]), 0), a, 0.35)
            continue
        f = a.astype(float); l = float(f @ x); m2 = float(f @ Q @ f); fr = l - np.floor(l + 1e-9); var = max(m2 - l * l, 0.0)
        if l > 0.2 and a.tobytes() not in ges: ges.add(a.tobytes()); aus.append((max(0.0, min(fr, 1 - fr) - 0.08) * max(0.0, 1 - var / 3) * 0.6, ("b", j), a, round(l, 3), round(var, 2), int(np.floor(l + 1e-9))))
    aus.sort(key=lambda z: -z[0]); return aus
class Baum:
    def __init__(s, C, C0, w, th, n, v, B, W, d): s.C, s.C0, s.w, s.th, s.n, s.v, s.B, s.W, s.d = C, C0, w, th, n, v, B, W, d; s.rand = E("RAND", 1.2e-4)
    def loeser(s, i, pr, zu):
        """Loeser fuer die Typen i mit den Bedingungen pr, wenn moeglich mit dem Zustand der Oberliste als Start"""
        q = Loeser(s.C[np.ix_(i, i)], s.C0[i], s.w[i].astype(float), s.th, s.n, pr=[(a[i].astype(float), k) for a, k in pr], r=min(E("RANG", 8), len(i)), kap=0.7, seed=E("SAAT", 0))
        if zu is None: return q, False
        alt, z = zu; pos = np.full(len(s.d), -1); pos[i] = np.arange(len(i)); ia = np.searchsorted(alt, i); z2 = {a: (b[ia] if a in ("U", "qs", "mu") else b[:, ia] if a == "A" else b) for a, b in z.items()}; neu = pos[alt]; g = (neu[z["I"]] >= 0) & (neu[z["J"]] >= 0)
        for a in ("I", "J"): z2[a] = neu[z[a][g]].astype(np.int32)
        for a in ("b", "Gk"): z2[a] = z[a][g]
        if z2["U"].shape[1] != q.r: return q, False
        q.lade(z2); return q, True
    def runden(s, q, i):
        for KS, tb in ((2 ** 14, 12), (2 ** 15, 18), (2 ** 17, 18), (2 ** 19, 20)):
            e = ganz(s.C[np.ix_(i, i)], s.C0[i], s.w[i], s.n, s.W, s.B, q, KS, tb)
            if e: e.update(art="blatt", i=i); return e
    def knoten(s, i, pr, zu, tiefe, weg):
        t0 = time.time(); q, warm = s.loeser(i, pr, zu); F = max(1.0, (len(i) / 300) ** 1.5); T0, T1 = E("T0", 2.0) * F, E("T1", 60.0) * F; lief = 0.0; fehl = 0; rand_ = "   " + "  " * tiefe + weg
        while True:
            gut = 5e-5; ok = q.lauf(s.v, rand=s.rand, zeit=T0 if lief == 0 else 2 * T0, gut=gut, neu_=6, warm=warm, gutmin=gut); lief += q.zeit; warm = True
            if ok:
                e = s.runden(q, i)
                if not e: fehl += 1; gut *= 2 ** fehl; q.lauf(s.v, rand=2 ** fehl * s.rand, zeit=5 * T0, gut=gut, gutmin=gut, warm=True); e = s.runden(q, i); lief += T1 / 4
                if e: print("%s Blatt %d Typen %.1f s, %d Funktionen" % (rand_, len(i), time.time() - t0, len(e["co"])), flush=True); return e
            best = q.mi; letzt = q.letzt if hasattr(q, "letzt") else q.zustand(); q.lade(letzt); X, x = q.moment(); kand = mengen(s.C[np.ix_(i, i)], s.d[i], X, x, q.basis(x, 0.15)) if np.isfinite(x).all() else []
            if kand and tiefe < 8 and (kand[0][0] > 0.08 or lief > T1 and kand[0][0] > 0.01): break
            if lief > T1: print("%s OFFEN %d Typen %.1f s Schlupf %.5f" % (rand_, len(i), time.time() - t0, best), flush=True); return dict(art="offen", i=i)
        _, art, a, p1, c, k = kand[0]; A = np.zeros(len(s.d), bool); A[i[a]] = True; nam = "%s%d" % (art[0], art[1] if art[0] == "d" else A.sum())
        if art[0] == "d": A = s.d == art[1]
        print("%s Teilung nach %s%s, %d Typen, Schlupf %.5f, %.1f s" % (rand_, nam, "<=%d" % k if k else "", len(i), best, time.time() - t0), flush=True); n0 = s.knoten(i[~A[i]] if k == 0 else i, pr if k == 0 else pr + [(~A, s.n - 1 - k)], (i, letzt), tiefe + 1, weg + " %s<=%d" % (nam, k))
        if n0["art"] == "offen": return dict(art="offen", i=i)
        n1 = s.knoten(i, pr + [(A, k + 1)], (i, letzt), tiefe + 1, weg + " %s>%d" % (nam, k)); return dict(art="offen" if n1["art"] == "offen" else "knoten", A=A, k=k, null=n0, eins=n1, i=i)
def blaetter(k): return [k] if k["art"] == "blatt" else blaetter(k["null"]) + blaetter(k["eins"])
if __name__ == "__main__":
    Z = pickle.load(open(sys.argv[1], "rb")); n, ziel = int(sys.argv[2]), sys.argv[3]; nur = sys.argv[4].split(",") if len(sys.argv) > 4 else None; s = Z["st"][n]; W, B = s["W"], s["B"]; aus, schlecht, t0 = [], [], time.time()
    hat = {(e["r"], e["p"]) for f in E("SCHON", "").split(",") if f for e in pickle.load(open(f, "rb"))}; F = sorted(((len(L), int(r), p, L, w, X) for r in s["leb"] for p, L, w, X in problem(Z, n, r)), key=lambda z: -z[0]); F = [x for x in F if (x[1], x[2]) not in hat and E("VON", 0) <= x[0] <= E("BIS", 10 ** 9) and (nur is None or wort(x[1]) in nur)]; print("offen", len(F), "Listen", [x[0] for x in F[:12]], flush=True)
    for N, r, p, L, w, X in F:
        assert N and w.min() * (n - 1) * n <= W; t1 = time.time(); k = Baum(cm(L, L).astype(np.int64), cm([r], L)[0].astype(np.int64), w, W / n, n, B + E("PLUS", 0.003), B, W, L // n3).knoten(np.arange(N), [], None, 0, "")
        if k["art"] == "offen": schlecht.append((wort(r), p, N))
        else: aus.append(dict(r=r, p=p, L=L.tolist(), X=X.tolist(), baum=k)); pickle.dump(aus, open(ziel, "wb"))
        print(wort(r), p, N, "OFFEN" if k["art"] == "offen" else "geloest, %d Faelle" % len(blaetter(k)), "%.1f s, gesamt %.0f s" % (time.time() - t1, time.time() - t0), flush=True)
    pickle.dump(aus, open(ziel, "wb")); print("fertig:", len(aus), "geloest, offen:", schlecht)
