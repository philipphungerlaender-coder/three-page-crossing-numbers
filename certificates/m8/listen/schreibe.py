"""Schreibt die Lean-Dateien in einem der Ordner Small (Listen mit 23 bis 38 Typen) und Small1 (16 bis 22).
  python3 schreibe.py ziel Small1 E19 x19.pkl y19.pkl[,y19_2.pkl]     ein Ordner E..: Zertifikat auf der Menge (von "zert.py runde") und die Loesungen der kurzen Listen (von baum.py); bei mehreren Loesungen wird die kleinste genommen
  python3 schreibe.py ziel Small1 Sep g.pkl                           Base und Sep: Zertifikat auf allen Typen (von "zert.py suche") fuer Listen mit einem Typ ausserhalb der Menge
ziel ist der Ordner K8 eines Lean-Projekts. Gibt es fuer einen Ordner E.. mehrere Laengen, stehen die Loesungen als n:Datei hintereinander."""
import os, pickle, shutil, sys, tempfile
import lean_listen as L
from zert import *
hier = os.path.dirname(os.path.abspath(__file__)); lade = lambda p: pickle.load(open(p, "rb"))
LAENGEN = {"Small": {"E38": [36, 37, 38], "E35": [33, 34, 35], "E32": [32], "E31": [30, 31], "E29": [29], "E28": [27, 28], "E26": [26], "E25": [25], "E24": [24], "E23": [23]}, "Small1": {"E%d" % n: [n] for n in range(16, 23)}}
SEP = {"Small": (range(8, 39), "D1.txt", None), "Small1": (range(16, 23), "D2.txt", (16, 22))}
def setze(quelle, ziel, inst):
    """Namensraum und Ordner umbenennen, nur Dateien mit neuem Inhalt schreiben"""
    n = 0; vb = SEP[inst][2]
    for r, _, fs in os.walk(quelle):
        for f in fs:
            t = open(os.path.join(r, f), encoding="utf-8").read().replace("BookCrossing.K8.Small", "BookCrossing.K8." + inst)
            if vb: t = t.replace("that can occur in lists of at most 38 types with few crossings", "that can occur in lists of %d to %d types with few crossings" % vb)
            p = os.path.join(ziel, inst, os.path.relpath(os.path.join(r, f), quelle)); os.makedirs(os.path.dirname(p), exist_ok=True)
            if not os.path.exists(p) or open(p, encoding="utf-8").read() != t: open(p, "w", encoding="utf-8").write(t); n += 1
    print(inst, n, "Dateien geschrieben")
if __name__ == "__main__":
    ziel, inst, art, zert_, *lsg = sys.argv[1:]; tmp = tempfile.mkdtemp(); L.ZIEL = os.path.join(tmp, "Small")
    if art == "Sep":
        ns, mg, _ = SEP[inst]; D = folgen(os.path.join(hier, mg)); Z = aussen(lade(zert_), D, 24, ns)
        X = L.Index(sorted(set(int(kan[a]) for a in Z["D"]))); L.basis_datei(X); L.aussen_dateien(Z, X, anf=min(ns)); print("Schranken:", {n: q["B"] for n, q in Z["st"].items()})
    else:
        L.FAELLE = LAENGEN[inst]; ns = L.FAELLE[art]; Z = lade(zert_); Z["st"] = {n: Z["st"][n] for n in ns}; X = L.Index(Z["R"]); G = {}
        for x in lsg:
            n, fs = x.split(":") if ":" in x else (ns[0], x); d = {}
            for e in (e for f in fs.split(",") for e in lade(f)):
                k = (int(e["r"]), int(e["p"])); u = L.umfang(e)
                if k not in d or u < d[k][0]: d[k] = (u, e)
            G[int(n)] = [e for _, e in d.values()]
        L.Fall(art, Z, X, G, "Tables of the certificate for " + L.woerter(ns)).alles(); print(art, {n: len(v) for n, v in G.items()}, "Listen")
    setze(os.path.join(tmp, "Small"), ziel, inst); shutil.rmtree(tmp)
