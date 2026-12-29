"""Quadratische Zertifikate mit Funktionen auf allen Typen (m = 8) fuer Listen ohne gutes Tripel.
Gesucht sind Kb Funktionen U auf den Typen und mu >= 0. P(x,y) = Summe_h <U(hx), U(hy)> ueber die 96 Symmetrien h, Omega der Term der Cluster, q_x = P(x,x) + mu Omega(x,x). Verlangt wird fuer jede Laenge n
   C(x,y) - P(x,y) - mu Omega(x,y) - (q_x + q_y) / (2 (n - 1)) >= 7 (n - 3) / (3 (n - 1)) + 2 E_n / (n (n - 1)) + z,   z = 0, a_n oder 2 a_n / n, wenn keiner, einer oder beide der Typen x, y ausserhalb der Menge A0 liegen, a_n = (B_n - E_n) / (n - 1).
Dann hat jede Liste ohne gutes Tripel mit n Typen mindestens 7/6 n (n - 3) + E_n Kreuzungen, und mindestens 7/6 n (n - 3) + B_n, wenn ein Typ ausserhalb von A0 vorkommt.
Minimiert wird die Summe der Quadrate aller Verletzungen (L-BFGS, Gradient in paarp.cpp) mit Multiplikatoren je Paar von Typen.

  python3 zert.py lies Small/E26 start.pkl                                                                       Zertifikat aus den Lean-Dateien, etwa als Startwert (Sep: ein Zertifikat auf allen Typen, E16 bis E38: auf der Menge)
  python3 zert.py suche start.pkl "38:-2.5:-0.6,35:-3:-0.6" A0.txt D1.txt rand Kb ziel.pkl aeussere innere      (statt der zweiten Datei auch alle: alle Folgen; NEU=k in der Umgebung nimmt laufend bis zu k Bahnen in A0 auf)
  python3 zert.py runde ziel.pkl D2.txt r.pkl 24 21,22                                                           ganze Zahlen mit 14 Bits fuer Listen aus der Menge mit 21 und 22 Typen, Schranken fuer K_{8,n} genau ab n = 24, kurze Listen je Wurzel
  python3 zert.py aussen ziel.pkl D1.txt s.pkl 24                                                               ganze Zahlen fuer ein Zertifikat auf allen Typen, Laengen 8 bis 38
Opt.lean (Ordner BookCrossing/K8) wird aus der Umgebungsvariablen K8 gelesen, sonst aus ../../../BookCrossing/K8."""
import ctypes, itertools, os, pickle, re, sys, time
from fractions import Fraction as Fr
from math import ceil
import numpy as np
hier = os.path.dirname(os.path.abspath(__file__)); K8 = os.environ.get("K8", os.path.join(hier, "../../../BookCrossing/K8")); m = 8; n3, n2 = 3 ** m, 1 << m; pot = 3 ** np.arange(m); dig = (np.arange(n3)[:, None] // pot) % 3; NT = m * n3
# ---------- Kreuzungen ----------
msk = np.stack([((dig == p) << np.arange(m)).sum(1) for p in range(3)], 1); _B = (np.arange(n2)[:, None] >> np.arange(m)) & 1; _c = np.zeros((m, n2, n2), np.int16)
for _d in range(m):
    _X = np.zeros((m, m), np.int64)
    for _i in range(m):
        for _j in range(m):
            _k = (_d + _j) % m
            if _i != _k and ((_i >= _d) != (_k < _i)): _X[_i, _j] = 1
    _c[_d] = _B @ _X @ _B.T
def kost(d, f, h):
    """Kreuzungen der Typen (0, f) und (d, h); in derselben Luecke die bessere Reihenfolge"""
    w = lambda d, f, h: sum(_c[d][msk[f, p], msk[h, p]] for p in range(3)); d %= m; return w(d, f, h) if d else np.minimum(w(0, f, h), w(0, h, f))
def cm(A, B):
    """Kreuzungen fuer zwei Listen von Typnummern g * 3^8 + f"""
    A, B = np.asarray(A), np.asarray(B); ga, fa = np.divmod(A, n3); gb, fb = np.divmod(B, n3); o = np.zeros((len(A), len(B)), np.int16)
    for d in range(m):
        i, j = np.nonzero((gb[None] - ga[:, None]) % m == d)
        if len(i): o[i, j] = kost(d, fa[i], fb[j])
    return o
# ---------- Symmetrien ----------
PERM = [np.array(p) for p in itertools.permutations(range(3))]; BILD = np.stack([p[dig] @ pot for p in PERM]); REV = dig[:, ::-1] @ pot; kan = np.minimum.reduce([np.minimum(b, b[REV]) for b in BILD]); REPS = np.flatnonzero(kan == np.arange(n3)); NR = len(REPS); ORB = np.searchsorted(REPS, kan)
wort = lambda f: "".join(map(str, dig[f])); zahl = lambda w: int((np.array(list(map(int, w))) * pot).sum()); _G, _F = np.divmod(np.arange(NT), n3); BILDER = []
for _p in range(6):
    for _r in (0, 1):
        _f = BILD[_p]; _f = REV[_f] if _r else _f
        for _t in range(m): BILDER.append((((-_G if _r else _G) + _t) % m) * n3 + _f[_F])
BILDER = np.array(BILDER, np.int32); H = len(BILDER); BT = np.ascontiguousarray(BILDER.T); YO = np.tile(ORB, m)
# ---------- Cluster: Folge -> (Luecke, Gruppe, Teil) ----------
OPT = {int(a): (int(b), int(c), int(d)) for a, b, c, d in re.findall(r"⟨(\d+), (\d+), (\d+), (\d+)⟩", open(os.path.join(K8, "Opt.lean"), encoding="utf-8").read())}; KL = np.full((m, n3), -1); TL = np.zeros((m, n3), np.int64)
for _a, (_g, _k, _p) in OPT.items():
    for _d in range(m): KL[_d, _a] = ((_d - _g) % m) * 6 + _k; TL[_d, _a] = _p
def omega(d, a, b):
    """1, -1 oder 0 fuer die Typen (0, a) und (d, b)"""
    return np.where((KL[0, a] >= 0) & (KL[0, a] == KL[d, b]), np.where(TL[0, a] == TL[d, b], 1, -1), 0)
lib = ctypes.CDLL(os.path.join(hier, "paarp.so")); ptr = lambda a: a.ctypes.data_as(ctypes.c_void_p); lang = ctypes.c_long
def lbfgs(fun, x, it, merk=20):
    """einfaches L-BFGS mit Armijo-Suche; fun -> (f, g)"""
    f, g = fun(x); S, Y, R = [], [], []; hist = [f]
    for _ in range(it):
        q = g.copy(); al = []
        for a, b, r in zip(S[::-1], Y[::-1], R[::-1]): t = r * float(a @ q); al.append(t); q -= t * b
        q *= float(S[-1] @ Y[-1]) / float(Y[-1] @ Y[-1]) if S else 1e-3 / max(1e-12, float(np.abs(g).max()))
        for a, b, r, t in zip(S, Y, R, al[::-1]): q += (t - r * float(b @ q)) * a
        d = -q; gd = float(g @ d)
        if gd >= 0: d = -g; gd = -float(g @ g); S, Y, R = [], [], []
        t = 1.0; ok = False
        for _ in range(12):
            xn = x + t * d; fn, gn = fun(xn)
            if fn <= f + 1e-4 * t * gd: ok = True; break
            t *= 0.4
        if not ok: break
        a, b = xn - x, gn - g; ab = float(a @ b)
        if ab > 1e-12 * float(b @ b): S.append(a); Y.append(b); R.append(1 / ab); S, Y, R = S[-merk:], Y[-merk:], R[-merk:]
        x, f, g = xn, fn, gn; hist.append(f)
        if f == 0: break
    return x, hist
class Zert:
    def __init__(s, st, Kb, A0, D):
        """st: Liste (n, E_n, B_n); D: Folgen, auf denen die Funktionen leben"""
        s.st, s.Kb = st, Kb; s.t = np.array([1 / (n - 1) for n, _, _ in st]); s.w_ = np.array([2 * E / (n * (n - 1)) for n, E, _ in st]); s.pen = np.array([[0.0, (B - E) / (n - 1), 2 * (B - E) / (n - 1) / n] for n, E, B in st]); al = np.arange(n3)
        s.C0 = np.empty((m, NR, n3), np.int8); s.Om = np.zeros((m, NR, n3), np.int8); s.Od = (KL[0, REPS] >= 0) * 1.0
        for d in range(m):
            for k, i in enumerate(REPS): s.C0[d, k] = kost(d, np.full(n3, i), al); s.Om[d, k] = omega(d, np.full(n3, i), al)
        s.rx = REPS.astype(np.int32); s.D = set(int(kan[a]) for a in D); s.Ri = np.array([k for k, r in enumerate(REPS) if int(r) in s.D]); s.Dc = np.flatnonzero(np.isin(kan, list(s.D))); s.setA(A0)
    def setA(s, A0): s.A0 = set(int(kan[a]) for a in A0); s.ind = np.array([0.0 if int(r) in s.A0 else 1.0 for r in REPS])
    def P(s, U, x, y): o = np.empty(len(x)); lib.pwertd(lang(len(x)), ptr(x), ptr(y), H, ptr(BT), lang(NT), s.Kb, ptr(U), ptr(o)); return o
    def q(s, U, mu): return s.P(U, s.rx, s.rx) + mu * s.Od
    def menge(s, U, mu, rand, grenze, hoechst):
        """Paare mit kleinem Schlupf"""
        R = REPS[s.Ri]; X = U[BILDER[:, R]].transpose(1, 0, 2).reshape(len(R), -1); qh = s.q(U, mu) / 2; Z = qh[s.Ri][:, None] + qh[ORB[s.Dc]][None] - 14 / 3; I2 = (s.ind[s.Ri][:, None] + s.ind[ORB[s.Dc]][None]).astype(np.int64); G = np.full(Z.shape, -9.0); I, Y, V = [], [], []; mi = 9.0; vl = vr = 0
        for t, w, a in zip(s.t, s.w_, s.pen): np.maximum(G, Z * t + w + a[I2], out=G)
        for d in range(m):
            S = s.C0[d][np.ix_(s.Ri, s.Dc)] - X @ U[BILDER[:, d * n3 + s.Dc]].transpose(1, 0, 2).reshape(len(s.Dc), -1).T - G - 7 / 3 - mu * s.Om[d][np.ix_(s.Ri, s.Dc)]; mi = min(mi, float(S.min())); vl += int((S < 0).sum()); vr += int((S < rand).sum()); a, b = np.nonzero(S < grenze); I.append(s.Ri[a]); Y.append(s.Dc[b] + d * n3); V.append(S[a, b])
        I, Y, V = map(np.concatenate, (I, Y, V))
        if len(V) > hoechst: o = np.argpartition(V, hoechst)[:hoechst]; I, Y = I[o], Y[o]
        return I, Y, mi, vl, vr
    def lade(s, i, y): s.b = [np.zeros(len(i)) for _ in s.t]; s.i, s.y = i.astype(np.int32), y.astype(np.int32); s.x = REPS[i].astype(np.int32); s.oy = YO[y]; d, f = np.divmod(y, n3); s.c = s.C0[d, i, f] - 7 / 3; s.w = s.Om[d, i, f].astype(np.float64); s.ie = (s.ind[s.i] + s.ind[s.oy]).astype(np.int64)
    def f(s, U, mu, rand):
        q = s.q(U, mu); z = (q[s.i] + q[s.oy]) / 2; a = s.c - s.w * mu - s.P(U, s.x, s.y); f = 0.0; G = 0; Gq = 0; s.Sj = []
        for b, t, w, al in zip(s.b, s.t, s.w_, s.pen): S = a - (z - 14 / 3) * t - w - al[s.ie]; s.Sj.append(S); d = np.maximum(rand + b - S, 0); f += float(d @ d); G = G + 2 * d; Gq = Gq + d * t
        wo = np.bincount(s.i, Gq, NR) + np.bincount(s.oy, Gq, NR); dU = np.empty_like(U); s.G = G; lib.pgradd(lang(len(s.x) + NR), ptr(np.concatenate([s.x, s.rx])), ptr(np.concatenate([s.y, s.rx])), ptr(np.concatenate([G, wo])), H, ptr(BT), lang(NT), s.Kb, ptr(U), ptr(dU)); return f, dU, float(G @ s.w) + float(wo @ s.Od)
    def lauf(s, U, mu, rand, au, inn, ziel, grenze=0.5, hoechst=400000, neu=0):
        t0 = time.time(); off = [(np.zeros(0, np.int64), np.zeros(0)) for _ in s.t]
        for k in range(au):
            i, y, mi, vl, vr = s.menge(U, mu, rand, grenze, hoechst); s.lade(i, y); key = i.astype(np.int64) * NT + y; s.f(U, mu, rand)
            for j in range(len(s.t)):      # Multiplikatoren uebernehmen und erhoehen
                bk, bv = off[j]; p = np.minimum(np.searchsorted(bk, key), max(len(bk) - 1, 0)); alt = np.where(bk[p] == key, bv[p], 0.0) if len(bk) else np.zeros(len(key)); b = np.maximum(alt + rand - s.Sj[j], 0) if k else alt; s.b[j] = b; o = np.flatnonzero(b > 0); o = o[np.argsort(key[o])]; off[j] = (key[o], b[o])
            print("%3d kleinster Schlupf %.5f verletzt %d, unter Rand %d, Menge %d, mu %.4f, |U| %.2f, %.0f s" % (k, mi, vl, vr, len(i), mu, float(np.abs(U).max()), time.time() - t0), flush=True); pickle.dump(dict(U=U, mu=mu, st=s.st, A0=sorted(s.A0), D=sorted(s.D), mi=mi), open(ziel + ".tmp", "wb")); os.replace(ziel + ".tmp", ziel)
            if mi > rand / 2: break
            def fun(z): f, dU, dm = s.f(np.ascontiguousarray(z[:-1].reshape(NT, s.Kb)), z[-1], rand); return f, np.append(dU.ravel(), dm)
            z, _ = lbfgs(fun, np.append(U.ravel(), mu), inn); U = np.ascontiguousarray(z[:-1].reshape(NT, s.Kb)); mu = max(z[-1], 0); s.f(U, mu, rand)
            if neu and k % 3 == 2 and k < au - 6:
                g = (np.bincount(s.i, s.G, NR) + np.bincount(s.oy, s.G, NR)) * s.ind; o = np.argsort(-g)[:neu]; o = o[g[o] > 0.1 * g.max()]; s.setA([int(r) for r, i_ in zip(REPS, s.ind) if i_ == 0] + [int(REPS[j]) for j in o]); print("      neu in A0:", " ".join(wort(REPS[j]) for j in o), "| jetzt", len(s.A0), "Bahnen", flush=True)
        return U, mu, mi
DELTA = {5: 1, 8: 1, 10: 1, 11: 2, 12: 1, 13: 1, 14: 2, 16: 2, 17: 3, 18: 1, 20: 1, 21: 1, 22: 1, 23: 2}      # um so viele Kreuzungen besser als 7 [(n-1)(n-2)/6] - (1, 3, 2) sind die Zeichnungen mit neun Typen
GENAU = sorted(map(int, os.environ.get("GENAU", "16,17,18,19,20,21,22,23").split(",")))      # Laengen unter 24, fuer die der genaue Wert gezeigt werden soll
def cmax(n1, n):
    """groesste Zahl von Kreuzungen, die fuer eine Liste ohne gutes Tripel mit n Typen auszuschliessen ist, wenn die Formel ab n1 und die Werte in GENAU gelten sollen"""
    k = max(-DELTA.get(n + 3 * j, 0) - 2 * j for j in range(20) if n + 3 * j >= n1 or n + 3 * j in GENAU)
    c = {0: Fr(-1), 1: Fr(-2, 3), 2: Fr(1, 3)}[n % 3] + k - 1 + Fr(7, 6) * n * (n - 3); assert c.denominator == 1; return int(c)
def runde(e, bits=14, w=12, D=None):
    """Funktionen auf ganze Zahlen runden: V, M, mu und die Schranken qt * u fuer die Diagonale"""
    U = e["U"].copy()
    if D is not None: U[~np.isin(np.tile(kan, m), D)] = 0
    nn = np.sqrt((U ** 2).sum(0)); U = U[:, nn > 1e-3 * nn.max()]; o = 2 ** (bits - 1); S = (o - 1) / np.abs(U).max(); V = np.rint(U * S); M = int(round(S * S)); mu = int(round(float(np.ravel(e["mu"])[0]) * M)); ix = np.arange(NR) if D is None else np.flatnonzero(np.isin(REPS, D)); X = V[BILDER[:, REPS[ix]]].transpose(1, 0, 2).reshape(len(ix), -1)
    q = np.rint((X * X).sum(1)).astype(np.int64) + mu * (KL[0, REPS[ix]] >= 0); u = int(ceil(q.max() / (2 ** w - 1))); qt = -(-q // u); assert (qt * u >= q).all() and qt.max() < 2 ** w; return V, M, mu, u, qt, ix, X
def listen(e, D, n1, ns):
    """Zertifikat auf D: Konstanten je n und die Wurzeln, zu denen die uebrigen Typen nur eine kurze Liste bilden. a (M C - P - mu Omega) - q_x - q_y - a l0 ist der Schlupf, a = 2 (n - 1)"""
    V, M, mu, u, qt, ix, X = runde(e, D=D); R = REPS[ix]; Dc = np.flatnonzero(np.isin(kan, D)); T = np.empty((len(R), m, len(Dc)), np.int64); QS = qt[:, None] + qt[np.searchsorted(R, kan[Dc])][None]; st = {}
    for d in range(m):
        P = X @ V[BILDER[:, d * n3 + Dc]].transpose(1, 0, 2).reshape(len(Dc), -1).T; assert np.abs(P).max() < 2 ** 52
        for k, r in enumerate(R): T[k, d] = M * kost(d, np.full(len(Dc), r), Dc).astype(np.int64) - np.rint(P[k]).astype(np.int64) - mu * omega(d, np.full(len(Dc), r), Dc)
    for n in ns:
        B = cmax(n1, n); a = 2 * (n - 1); H_ = a * T - (u * QS)[:, None, :]; l0 = int(H_.min()) // a; W = 2 * a * M * B - a * l0 * (n * n - n); l1 = l0 + max(W // (n * a) + 1, 0); l2 = l0 + (W // (n * (n - 1) * a) + 1 if W >= 0 else 0); S = H_ - a * l0; leb = np.flatnonzero(S.reshape(len(S), -1).min(1) < a * (l2 - l0)); st[n] = dict(n=n, B=B, a=a, l0=l0, l1=l1, l2=l2, W=W, leb=[int(R[i]) for i in leb])
        print("n = %d: auszuschliessen %d Kreuzungen, Schranke %.3f, %d Wurzeln mit kurzer Liste, laengste %d Typen" % (n, B, l0 * n * (n - 1) / 2 / M, len(leb), max([int((S[i] < a * (l1 - l0)).sum()) for i in leb] + [0])), flush=True)
    return dict(V=V.astype(np.int32), bits=14, w=12, M=M, mu=[mu], u=u, qt=qt, R=R, Dc=Dc, T=T, QS=QS, D=list(D), m=m, st=st)
def aussen(e, D, n1, ns=range(8, 39)):
    """Zertifikat auf allen Typen: Konstanten l0, la, lb fuer Paare mit keinem, einem und zwei Typen ausserhalb von D"""
    V, M, mu, u, qt, _, X = runde(e); inD = np.isin(REPS, D); kl = (~inD[:, None]).astype(int) + (~inD[ORB][None]).astype(int); QS = u * (qt[:, None] + qt[ORB][None]); l = np.full((len(ns), 3), 2 ** 62, np.int64); al = np.arange(n3); st = {}
    for d in range(m):
        T = np.stack([M * kost(d, np.full(n3, r), al).astype(np.int64) - mu * omega(d, np.full(n3, r), al) for r in REPS]) - np.rint(X @ V[BILDER[:, d * n3:(d + 1) * n3]].transpose(1, 0, 2).reshape(n3, -1).T).astype(np.int64)
        for i, n in enumerate(ns):
            a = 2 * (n - 1); H_ = a * T - QS
            for k in range(3): l[i, k] = min(l[i, k], int(H_[kl == k].min()) // a)
    for i, n in enumerate(ns):
        a = 2 * (n - 1); l0, la, lb = map(int, l[i]); lb = min(lb, la); l0 = min(l0, la, lb); B = cmax(n1, n); W = 2 * a * M * B - a * l0 * (n * n - n); da = min(la - l0, n * (lb - l0) // 2); st[n] = dict(n=n, B=B, a=a, l0=l0, la=l0 + da, lb=lb, W=W, ok=W < 2 * a * da * (n - 1), plain=W < 0)
        print("n = %d: auszuschliessen %d Kreuzungen, Schranke %.3f, mit einem Typ ausserhalb %.3f: %s" % (n, B, l0 * n * (n - 1) / 2 / M, (l0 * n * (n - 1) + 2 * da * (n - 1)) / 2 / M, "alle Listen" if st[n]["plain"] else "ok" if st[n]["ok"] else "SCHEITERT"), flush=True)
    return dict(V=V.astype(np.int32), M=M, mu=[mu], u=u, qt=qt, bits=14, w=12, st=st, D=list(D), REPS=REPS, n1=n1)
def lies(name):
    """Zertifikat aus den Lean-Dateien (Ordner K8/name, etwa Small1/E19 oder Small1/Sep) als reelle Funktionen; Startwert fuer die Suche oder zum Nachrechnen"""
    text = lambda *n: open(os.path.join(K8, *n) + ".lean", encoding="utf-8").read(); inst, art = name.split("/"); D = text(inst, art, "Data"); C = text(inst, art, "Cert"); wert = lambda a: int(re.search(r"^  %s := (\d+)" % a, C, re.M).group(1)); v, M, mu = wert("v"), wert("M"), wert("mu")
    feld = lambda x, b, l: np.unpackbits(np.frombuffer(x.to_bytes((b * l + 7) // 8, "little"), np.uint8), bitorder="little")[:b * l].reshape(l, b).astype(np.int64) @ (1 << np.arange(b, dtype=np.int64))
    if art == "Sep": U = np.stack([np.concatenate([feld(int(z, 16), v, n3) for z in re.findall(r"=> (0x[0-9a-f]+)", t)]) - 2 ** (v - 1) for t in re.findall(r"def f\d+ : Nat → Nat\n((?:  \| .*\n)+)", D)], 1)
    else:
        N = int(re.search(r"\(Nat\.blt \(dgt 11 inv c\) (\d+)\)", text(inst, "Sep", "Cert")).group(1)); cds = feld(int(re.search(r"def cds : Nat := (0x[0-9a-f]+)", text(inst, "Base")).group(1), 16), 13, N); T = [feld(int(z, 16), v, 8 * N).reshape(N, 8) - 2 ** (v - 1) for z in re.findall(r"def t\d+ : Nat := (0x[0-9a-f]+)", D)]; U = np.zeros((NT, len(T)), np.int64)
        for k, t in enumerate(T):
            for g in range(m): U[g * n3 + cds, k] = t[:, g]
    return dict(U=U / M ** 0.5, mu=mu / M)
def folgen(p): return [int(r) for r in REPS] if p == "alle" else [int(kan[zahl(z)]) for z in open(p).read().split()]
if __name__ == "__main__":
    art, args = sys.argv[1], sys.argv[2:]; E = os.environ.get
    if art == "lies": pickle.dump(lies(args[0]), open(args[1], "wb")); sys.exit()
    e = pickle.load(open(args[0], "rb"))
    if art == "suche":
        st = [(int(q[0]), float(q[1]), float(q[2])) for q in (z.split(":") for z in args[1].split(","))]; s = Zert(st, int(args[5]), folgen(args[2]), folgen(args[3])); X = e["U"]; Kb = s.Kb; X = np.hstack([X, np.random.default_rng(0).normal(size=(NT, Kb - X.shape[1])) * 3e-2]) if X.shape[1] < Kb else X; X = np.ascontiguousarray(X).astype(np.float64); X[~np.isin(np.tile(kan, m), list(s.D))] = 0
        s.lauf(X, float(np.ravel(e["mu"])[0]), float(args[4]), int(args[7]), int(args[8]), args[6], grenze=float(E("GRENZE", 0.5)), neu=int(E("NEU", 0)))
    elif art == "runde": pickle.dump(listen(e, folgen(args[1]), int(args[3]), list(map(int, args[4].split(",")))), open(args[2], "wb"))
    elif art == "aussen": pickle.dump(aussen(e, folgen(args[1]), int(args[3])), open(args[2], "wb"))
