"""Schreibt die Lean-Daten eines Zertifikats mit Funktionen auf allen Typen.  Aufruf: lean8n.py R.pkl Zielordner Namensraum"""
import sys, os, pickle
import numpy as np
from basis import *
def hexz(x): return "0x%x" % x
def gepackt(T, v):
    """Summe T[c] 2^(v c)"""
    x = 0
    B = np.zeros(len(T) * v, np.uint8)
    for i in range(v): B[i::v] = (np.asarray(T, dtype=np.int64) >> i) & 1
    return int.from_bytes(np.packbits(B, bitorder="little").tobytes(), "little")
def daten(R, ns, pfad):
    v = R["bits"]; o = 2 ** (v - 1); V = R["V"]; Kb = V.shape[1]; J = 6 * 2 * Kb * m; w = R["w"]; qt = np.zeros(n3, np.int64); REPS = np.flatnonzero(kan == np.arange(n3)); qt[:] = R["qt"][np.searchsorted(REPS, kan)]
    Zm = R["M"] * m * m + 2 * o * J * 2 ** v; H = max([N * Zm for N, e, l in R["sup"]] + [N * (J * o * o + l) + 2 * e * R["u"] * 2 ** w for N, e, l in R["sup"]] + [Zm, J * 4 ** v]); c = int(H).bit_length()
    s = ["import BookCrossing.Cyclic.FullRow", "import BookCrossing.Cyclic.Compact", "/-! Tables of the certificate for `m = %d`: eight functions on the types, one table for every gap, with %d bits for every page function. -/" % (m, v), "namespace BookCrossing.%s" % ns, "open BookCrossing.Cyclic", ""]
    for k in range(Kb):
        s.append("def fn%d : Nat → Nat" % k)
        for g in range(m): s.append("  | %s => %s" % (str(g) if g < m - 1 else "_", hexz(gepackt(V[g * n3:(g + 1) * n3, k] + o, v))))
    s.append("def qs : Nat := " + hexz(gepackt(qt, w))); s.append("end BookCrossing.%s" % ns)
    os.makedirs(pfad, exist_ok=True); open(os.path.join(pfad, "Data.lean"), "w").write("\n".join(s) + "\n"); print("c", c, "b", c + 1, "J*o*o", J * o * o, "Groesse", os.path.getsize(os.path.join(pfad, "Data.lean")))
    return dict(c=c, v=v, w=w, Kb=Kb, J=J, o=o)
if __name__ == "__main__":
    R = pickle.load(open(sys.argv[1], "rb")); print(daten(R, sys.argv[3], sys.argv[2])); print("M", R["M"], "mu", R["mu"], "u", R["u"], "sup", R["sup"])
