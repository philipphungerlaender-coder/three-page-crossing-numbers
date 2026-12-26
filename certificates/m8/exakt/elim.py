"""Lineares System der erzwungenen Zeilen: Unbekannte r[a,p,h,S] (Einseitentafeln der Zeilen zu A_0 und A'_0), rechte Seite linear in den Gewichten w (Bahnen) - exakte Elimination."""
import pickle, sys
from fractions import Fraction as Fr
from geo8 import *
T, O, K = pickle.load(open("klassen.pkl", "rb")); E = pickle.load(open("erzw.pkl", "rb"))
kl = np.arange(N3)
for p in PERM: kl = np.minimum(kl, DIG @ (0 * POT) + p[DIG] @ POT)
kl = np.minimum(kl, kl[REVF]); kl = np.minimum(kl, kl[kl]); BV, BN = np.unique(kl, return_inverse=True); print("Bahnen", len(BV))
opt = set(O); OB = sorted({int(BN[f]) for _, f in O}); print("optimale Bahnen", [fo(BV[b]) for b in OB])
IP = lambda p: tuple(p.index(c) for c in range(3))
def zeile(a, h, f):
    """Linearform (dict Unbekannte -> Koeffizient) von P(a_0^id, (h, f))"""
    if a in "Aa": return {(a, p, h % 8, int(MSK[f, p])): 1 for p in range(3)}
    z = {}
    for b, g, p in (("A", 3, (1, 2, 0)), ("a", 5, (2, 0, 1))):
        q = np.array(IP(p)); f2 = int(perm(q, f))
        for k in zeile(b, h - g, f2): z[k] = z.get(k, 0) - 1
    return z
if __name__ == "__main__":
    # Gleichungen: Zeile(s) - (3C-7) * w_s = 0 * ... wir setzen Einheiten: Zeile = (w_s + 1) (3C - 7), w = 1 auf optimalen Bahnen
    gl = []
    for (a, h, f), C in E.items():
        z = dict(zeile(a, h, f)); b = int(BN[f]); c = 3 * C - 7
        if b in OB: gl.append((z, {}, 2 * c))
        else: gl.append((z, {b: c}, c))                   # Zeile = c w_b + c
    # alle optimalen Typen: Klassen haben gleiche Werte und die Tripelbeziehung; Gramwerte g[a, h, Klasse] als zusaetzliche Unbekannte
    kn = {}
    for k, v in enumerate(K):
        for i in v: kn[i] = k
    name, KT = pickle.load(open("namen.pkl", "rb"))
    for i, (h, f) in enumerate(O):
        g, b, p = name[kn[i]]
        for a in "Aa":
            z = dict(zeile(a, h, f))
            # Wert = Gram(a_0^id, b_h^p); fuer B aus A und A'
            if b in "Aa": z[("G", a, b, h, p)] = -1
            else:
                # B_h^p = -(A_{h-5}^{p o inv(201)} + A'_{h-3}^{...})
                pp = tuple(int(c) for c in p); q = IP((2, 0, 1)); p0 = tuple(pp[q[c]] for c in range(3)); p1 = tuple(p0[(1, 2, 0)[c]] for c in range(3))
                z[("G", a, "A", (h - 5) % 8, "".join(map(str, p0)))] = 1; z[("G", a, "a", (h - 3) % 8, "".join(map(str, p1)))] = 1
            gl.append((z, {}, 0))
    print("Gleichungen", len(gl), "Unbekannte", len({k for z, _, _ in gl for k in z}))
    pickle.dump(gl, open("gl.pkl", "wb"))
    # Elimination: zuerst Unbekannte r (Pivot +-1), dann G
    zl = [(dict(z), dict(w), c) for z, w, c in gl]; sp = {}
    for i, (z, _, _) in enumerate(zl):
        for a in z: sp.setdefault(a, set()).add(i)
    akt = set(range(len(zl))); piv = 0; rest = []; maxk = 1; proj = []
    while akt:
        best = None
        for i in akt:
            z = zl[i][0]
            for a, b in z.items():
                if abs(b) == 1:
                    k = (len(sp[a]) - 1) * (len(z) - 1) + (1000000 if a[0] == "G" else 0)
                    if best is None or k < best[0]: best = (k, i, a)
            if best and best[0] == 0: break
        if best is None: break
        _, i, a = best; z, w, c = zl[i]; b = z[a]; akt.discard(i); piv += 1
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
        akt = {j for j in akt if zl[j][0] or not rest.append(j)}
    print("Pivots", piv, "uebrig ohne +-1", len(akt), "groesster Koeffizient", maxk); 
    bed = [(zl[j][1], zl[j][2]) for j in rest if zl[j][1] or zl[j][2]]; print("Bedingungen an w", len(bed), "leere", sum(1 for j in rest if not zl[j][1] and not zl[j][2])); print("davon Widerspruch", [c for w, c in bed if not w])
    for j in list(akt)[:20]: print("ohne Pivot", zl[j])
    pickle.dump(bed, open("wbed.pkl", "wb"))
    for w, c in bed[:12]: print({fo(BV[b]): v for b, v in w.items()}, c)
