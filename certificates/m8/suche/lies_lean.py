"""Liest die beiden Zertifikate aus den Lean-Dateien (Data1, Data2, Cert).  Aufruf: python3 lies_lean.py <Ordner BookCrossing/K8>
Schreibt lang.pkl und kurz.pkl (ganzzahlig, fuer lean39.py) und start_lang.pkl und start_kurz.pkl (Startwerte fuer straf3.py)."""
import re, sys, pickle
from basis import *
def feld(text, bit, laenge):
    x = int(text, 16); b = np.unpackbits(np.frombuffer(x.to_bytes((bit * laenge + 7) // 8, "little"), np.uint8), bitorder="little")[:bit * laenge].reshape(laenge, bit); return b.astype(np.int64) @ (1 << np.arange(bit, dtype=np.int64))
def lies(ordner):
    L = lambda n: open("%s/%s.lean" % (ordner, n), encoding="utf-8").read(); D = L("Data1") + L("Data2"); T = {n: re.findall(r"=> (0x[0-9a-f]+)", r) for n, r in re.findall(r"def (\w+) : Nat → Nat\n((?:  \| \w+ => 0x[0-9a-f]+\n)+)", D)}; Q = dict(re.findall(r"def (\w+) : Nat := (0x[0-9a-f]+)", D)); aus = {}; VERT = np.flatnonzero(kan == np.arange(n3))
    for name, b in re.findall(r"noncomputable def (\w+) : FC where\n((?:  .*\n)+)", L("Cert")):
        f = {a: x.strip() for a, x in re.findall(r"  (\w+) := (.*)\n", b)}; v, w = int(f["v"]), int(f["w"]); fam = [x.split()[-1] for x in f["fam"].strip("[]").split(", ") if x.startswith("w1")]; sup = [tuple(map(int, z)) for z in re.findall(r"\((\d+), (\d+), (\d+)\)", f["sup"])]
        V = np.stack([np.concatenate([feld(t, v, n3) for t in T[n]]) for n in fam], 1) - 2 ** (v - 1); aus[name] = dict(M=int(f["M"]), mu=[int(f["mu"])], u=int(f["u"]), qt=feld(Q[f["qt"].split()[-1]], w, n3)[VERT], sup=sup, V=V.astype(np.int32), bits=v, m=m, w=w)
    return aus
if __name__ == "__main__":
    R = lies(sys.argv[1])
    for name, datei in (("C8", "lang"), ("D8", "kurz")):
        r = R[name]; pickle.dump(r, open(datei + ".pkl", "wb")); M = r["M"]; E = lambda N, l: (l / M - L0 + 2 * LIN / N) * (N // 2 + 1) * (N // 2) / 2; st = [(float(N // 2 + 1), round(E(N, l), 3)) for N, e, l in r["sup"] if e]
        pickle.dump(dict(U=r["V"] / M ** 0.5, mu=np.array(r["mu"]) / M, st=st, kap=r["sup"][0][2] / M - L0 if r["sup"][0][1] == 0 else -0.5, rand=1e-4), open("start_%s.pkl" % datei, "wb")); print(name, "M", M, "Stuetzstellen (n, Schranke fuer E):", st)
