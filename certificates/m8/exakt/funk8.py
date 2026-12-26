"""Reelle Drehfunktionen aus den Bloecken der numerischen Loesung: P(s,t) = sum_phi sum_r (...). A-Teil (wirkt auf optimale Typen) und B-Teil (verschwindet dort)."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "numerik"))
from geo8 import *
import pickle
from rel import Rel
TH = 2 * np.pi / 8; E2 = np.array([[1, -1, 0], [1, 1, -2]]) / np.sqrt([[2], [6]])
KLA = {"A": fn("22111000"), "a": fn("02211100"), "B": fn("12211000")}
def bloecke(r, F):
    """je Block die komplexen Funktionen z(S) = e(S) + i o(S) (Spalten)"""
    aus = []
    for (teil, j, art, n), f in zip(r.bl, F):
        E, O = r.F[teil]; ne = E.shape[1]; f = np.asarray(f, float); assert f.shape[0] == n, (f.shape, n)
        aus.append((teil, j, art, (E @ f).astype(complex) if art == "E" else (1j * (O @ f)) if art == "O" else E @ f[:ne] + 1j * (O @ f[ne:])))
    return aus
def opt_werte(teil, j, z):
    """Auswertungen auf A_0, a_0 (Zeilen komplex): T: Summe, S: zwei Koordinaten"""
    L = []
    for a in "Aa":
        m = MSK[KLA[a]]
        for w in ([np.ones(3)] if teil == "t" else [E2[0], E2[1]]): L.append(sum(w[p] * z[m[p]] for p in range(3)))
    return np.array(L)
def trenne(bl):
    """Drehung der Spalten: zuerst A-Teil, dann Funktionen, die auf den optimalen Typen verschwinden"""
    aus = []
    for teil, j, art, z in bl:
        L = opt_werte(teil, j, z)
        # reelle Drehung der Spalten (die Kerne sind reell in e, o): Zeilen Re und Im
        R = np.vstack([L.real, L.imag]); u, sv, vt = np.linalg.svd(R, full_matrices=True); r = int((sv > 1e-9 * max(1e-30, sv[0])).sum()); z = z @ vt.T; zb = z[:, r:]; ub, sb, vb = np.linalg.svd(np.vstack([zb.real, zb.imag]), full_matrices=False); z = np.hstack([z[:, :r], zb @ vb.T]); aus.append((teil, j, art, z, r, sv)) 
    return aus
def drehfunktionen(tr):
    """Listen TA, TB, SA, SB von Feldern [r, S]; S-Funktionen in der Normierung sum_{p<q} (Differenzen)"""
    aus = {}
    for teil in "ts":
        n = 1.0 if teil == "t" else 1 / np.sqrt(3); r_ = np.arange(8)
        for ab in "AB":
            sp = {}
            for t, j, art, z, r, sv in tr:
                if t != teil: continue
                w = z[:, :r] if ab == "A" else z[:, r:]
                if j in (0, 4): w = (w.real if art == "E" else w.imag)[:, :] / np.sqrt(8); sp.setdefault(j, []).append([w[None, :, k] * ((-1.0) ** r_)[:, None] if j == 4 else np.repeat(w[None, :, k], 8, 0) for k in range(w.shape[1])])
                else: sp.setdefault(j, []).append([0.5 * (np.exp(1j * TH * j * r_)[:, None] * w[None, :, k]).real for k in range(w.shape[1])])
            sp = {j: sorted([f for l in L for f in l], key=lambda f: -float((f * f).sum())) if ab == 'B' else [f for l in L for f in l] for j, L in sp.items()}; K = max(len(l) for l in sp.values()); aus[teil + ab] = [n * sum(l[k] for l in sp.values() if k < len(l)) for k in range(K)]
    return aus
def tafel_kern(fT, fS):
    """K1, K2 je Abstand 0..7 aus den Drehfunktionen"""
    X = np.stack(fT).transpose(1, 0, 2) if len(fT) else np.zeros((8, 0, 256)); Y = np.stack(fS).transpose(1, 0, 2) if len(fS) else np.zeros((8, 0, 256)); K1 = np.zeros((8, 256, 256)); K2 = np.zeros((8, 256, 256))
    for d in range(8):
        A = sum(X[r].T @ X[(r + d) % 8] for r in range(8)); B = sum(Y[r].T @ Y[(r + d) % 8] for r in range(8)); K1[d] = A + 2 * B; K2[d] = A - B     # 3 sum_p b b' - (sum b)(sum b')
    return K1, K2
def pwert(K, s, t): d = (t[0] - s[0]) % 8; a, b = MSK[s[1]], MSK[t[1]]; return sum((K[0] if p == q else K[1])[d][a[p], b[q]] for p in range(3) for q in range(3))
SM = {"A": [[0b11, 0b10000010, 0b10000011], [0b11100], [0b1100000, 0b11100000, 0b1100001]], "a": [[0b110, 0b111, 0b10000110], [0b111000], [0b1000001, 0b11000000, 0b11000001]], "B": [[0b110, 0b111, 0b10000110], [0b11000, 0b11001, 0b10011000], [0b1100000, 0b11100000, 0b1100001]]}    # Sondermengen je Farbe 2, 1, 0
SOND = sorted({x for v in SM.values() for l in v for x in l}); assert len(SOND) == 17
EI = np.array([[(x >> i & 1) - 1 / 3 for i in range(8)] for x in range(256)])
def eichT(phi, ziel=None):
    """Eichung einer T-Funktion [8, 256]: Werte auf den Sondermengen = Normalform aus den Klassensummen (sonst 0); groesster Betrag wird nebenbei klein gehalten"""
    phi = phi.copy(); 
    for r in range(8):
        v = phi[r]; soll = np.zeros(256); w = {a: v[SM[a][0][0]] + v[SM[a][1][0]] + v[SM[a][2][1 if a != "B" else 0]] for a in "Aa"}; m = MSK[KLA["B"]]; w["B"] = v[m].sum(); w["A"] = v[MSK[KLA["A"]]].sum(); w["a"] = v[MSK[KLA["a"]]].sum()
        for a in "AaB":
            for x in SM[a][1]: soll[x] = w[a]
        c = np.linalg.lstsq(EI[SOND], soll[SOND] - v[SOND], rcond=1e-10)[0]; rest = np.abs(v[SOND] + EI[SOND] @ c - soll[SOND]).max(); assert rest < 1e-7, rest
        # freie Eichrichtungen (Kern auf den Sondermengen): kleinste Quadrate ueber alle Mengen
        u, sv, vt = np.linalg.svd(EI[SOND]); N = vt[(sv > 1e-9).sum():].T; g = v + EI @ c; h = EI @ N; g = g - h @ np.linalg.lstsq(h, g, rcond=None)[0]; phi[r] = g
    return phi
def eichS(phi):
    """S-Funktion: Wert auf {5,6} (Farbe 0 von A und B) = 0"""
    return phi - phi[:, [0b1100000]]
