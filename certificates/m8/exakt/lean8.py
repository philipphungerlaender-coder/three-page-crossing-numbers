"""Lean-Daten zu einem Zertifikat fuer m = 8. Aufruf: zert.pkl Zielordner(K8)"""
import pickle, sys, os
import numpy as np
def packe(x, b):
    x = [int(a) for a in x]; k = b
    while len(x) % 2 == 0 and len(x) > 1: x = [x[2 * i] | (x[2 * i + 1] << k) for i in range(len(x) // 2)]; k *= 2
    while len(x) > 1: assert len(x) % 3 == 0; x = [x[3 * i] | (x[3 * i + 1] << k) | (x[3 * i + 2] << 2 * k) for i in range(len(x) // 3)]; k *= 3
    return x[0]
def fn_(e, a, art):
    """(Gewicht, Mittelwert o, Tafel mit Werten in [0, 2 o))"""
    a = np.asarray(a, dtype=object)
    if art == "T": o = max(abs(int(x)) for x in a.reshape(-1)) + 1; x = a + o
    else: mi = min(int(x) for x in a.reshape(-1)); x = a - mi; o = (max(int(y) for y in x.reshape(-1)) + 2) // 2
    return int(e), int(o), x
def daten(zt):
    T = [fn_(e, a, "T") for e, a in zt["rT"]]; S = [fn_(e, a, "S") for e, a in zt["rS"]]; w = [int(x) for x in zt["w"][zt["BN"]]]; g = zt["g"][zt["BN"]]; gs = []
    for k in range(g.shape[1]):
        o = 1 << int(int(np.abs(g[:, k]).max()) + 1 - 1).bit_length()                # Zweierpotenz > groesster Betrag
        if np.abs(g[:, k]).max() > 0: gs.append((o, [int(x) + o for x in g[:, k]]))
    return T, S, w, gs
def stellen(zt, T, S, w, gs):
    M = int(zt["M"]); wT = 8 * sum(e * o * o for e, o, _ in T); wS = 8 * sum(e * o * o for e, o, _ in S); K = sum(o * o for o, _ in gs); wm = (1 << max(w).bit_length()) - 1; bed = [27 * wT + 24 * wS, 12 * (wT + wS) + 1, 5 * K + 1, 2 * wm + 4 * K + 1, 7 * M * (2 * wm + K) + 9 * wT + 12 * wS, 3 * M * (2 * wm + K) * 64 + 9 * wT + 12 * wS + 1]; c = max(bed).bit_length(); print("Stellen: Bedingungen (2^)", [round(float(np.log2(float(x))), 1) for x in bed], "c", c); return c, wm
if __name__ == "__main__":
    zt = pickle.load(open(sys.argv[1], "rb")); ziel = sys.argv[2]; os.makedirs(ziel, exist_ok=True); T, S, w, gs = daten(zt); c, wm = stellen(zt, T, S, w, gs); b = c + 1; M = int(zt["M"])
    bits = lambda n: max(1, int(n - 1).bit_length())                          # Stellen fuer Werte < n
    stufen = lambda n: sorted({n}); ob = sorted({bits(2 * t[1]) for t in T + S}); gr = [6, 12, max(x for x in ob if x < ob[-1] - 3), ob[-1]]; vv = lambda t: min(x for x in gr if x >= bits(2 * t[1])); vg = max(bits(2 * o) for o, _ in gs); print("kurze Stellen", gr, vg)
    f = lambda t: f"  ⟨{t[0]}, {t[1]}, tab {vv(t)} [{', '.join(hex(packe(r, vv(t))) for r in t[2])}]⟩"
    s = "import BookCrossing.Cyclic.Compact\n/-! Certificate for `m = 8`: integer functions on the one-page types, one packed table over all subsets of the a-vertices for every gap,\nand functions on all page functions for the weights of the pairs. The numbers are stored with short digits; `wide2` and `wide3` expand them. -/\nnamespace BookCrossing.K8\nopen BookCrossing.Cyclic\n"
    s += f"/-- the tables of a function for the eight gaps, stored with digits of `v` bits -/\nnoncomputable def tab (v : Nat) (L : List Nat) : Nat → Nat := fun r => wide2 v {b} 8 0 (L.getD r 0)\n"
    s += "noncomputable def rT : List CFn := [\n" + ",\n".join(f(t) for t in T) + "]\n" + "noncomputable def rS : List CFn := [\n" + ",\n".join(f(t) for t in S) + "]\n"
    vw = bits(wm + 1); s += f"/-- table of the weights over all page functions -/\nnoncomputable def wt : Nat := wide3 {vw} {b} 8 0 " + hex(packe(w, vw)) + "\n/-- functions of second order: offset and table over all page functions -/\nnoncomputable def gs : List (Nat × Nat) := [\n" + ",\n".join(f"  ({o}, wide3 {vg} {b} 8 0 {hex(packe(x, vg))})" for o, x in gs) + "]\n"
    s += f"noncomputable def Q8 : WC := ⟨4, {c}, rT, rS, {M}, 3, 7, {wm}, wt, gs⟩\nend BookCrossing.K8\n"; open(os.path.join(ziel, "Data.lean"), "w").write(s); print("Funktionen", len(T), len(S), "g", len(gs), "Datei", len(s) // 1000, "kB", "kurze Stellen T", sorted({bits(2 * t[1]) for t in T}), "S", sorted({bits(2 * t[1]) for t in S}), "g", sorted({bits(2 * o) for o, _ in gs}), "w", vw)
