"""Exakte Werte nu_k(K_{m,n}) in Serie (festes m, k): Zaehlkette + vollstaendige Aufzaehlung im Typenmodell.

Fuer n = 2, 3, ... startet t bei der Zaehlschranke ceil(n*nu(n-1)/(n-2)). enum2 zaehlt alle Typ-Multimengen
mit relaxierten Kosten <= t bis auf Symmetrie auf. Leer: nu(n) > t. Sonst wird geprueft, ob eine der Klassen in
jeder Luecke eine Reihenfolge hat, die alle paarweisen Minima annimmt; diese Zeichnung wird unabhaengig vom
Typenmodell nachgezaehlt (Abwechseln der Endpunkte auf dem Spine) und beweist nu(n) <= t.

Aufruf: python3 exakt.py m k n_max [Sekundenlimit gesamt]
"""
import itertools, json, os, subprocess, sys, time
import numpy as np
from typen import kostenmatrix

class Modell:
    def __init__(self, m, k):
        self.m, self.k = m, k
        self.F, C, C0 = kostenmatrix(m, k)
        self.C, self.C0 = C, C0; self.N = len(C); self.nf = len(self.F)
        nf, N = self.nf, self.N
        wert = k ** np.arange(m - 1, -1, -1); T = np.arange(N); g = T // nf; f = self.F[T % nf].astype(int); G = []
        for r in range(m):
            for s in (0, 1):
                phi = [((-a if s else a) + r) % m for a in range(m)]
                g2 = ((1 - g if s else g) + r) % m; f2 = np.zeros_like(f); f2[:, phi] = f
                for p in itertools.permutations(range(k)): G.append(g2 * nf + np.array(p)[f2] @ wert)
        self.G = np.array(G, dtype=np.uint16); rng = np.random.default_rng(0)
        for q in self.G:                                   # Invarianz an Stichproben aller Gruppenelemente
            a = rng.integers(0, N, 3000); b = rng.integers(0, N, 3000)
            assert (C[q[a], q[b]] == C[a, b]).all()
        self.pre = f"d{m}{k}"
        C.astype(np.uint8).tofile(self.pre + "_C.bin"); self.G.tofile(self.pre + "_G.bin")
    def name(self, t): return f"L{t // self.nf}:" + "".join(map(str, self.F[t % self.nf]))
    def ordnung(self, cnt):
        out = {}; ts_alle = np.flatnonzero(cnt)
        for l in range(self.m):
            rest = [int(t) for t in ts_alle if t // self.nf == l]; folge = []
            while rest:
                frei = [t for t in rest if all(self.C0[u, t] >= self.C0[t, u] for u in rest if u != t)]
                if not frei: return None
                folge.append(frei[0]); rest.remove(frei[0])
            out[l] = folge
        return out
    def zaehle(self, cnt, folge):
        spine = []
        for l in range(self.m):
            for t in folge[l]: spine += [("B", self.F[t % self.nf])] * int(cnt[t])
            spine.append(("A", l))
        ges = 0
        for s in range(self.k):
            K = np.array([(min(i, j), max(i, j)) for i, (x, f) in enumerate(spine) if x == "B" for j, (y, a) in enumerate(spine) if y == "A" and f[a] == s])
            if len(K):
                u, v = K[:, 0], K[:, 1]; ges += sum(int(((u > p) & (u < q) & (v > q)).sum()) for p, q in K)
        return ges, "".join(x for x, _ in spine)

def satz6(m, n, k):
    r, s = m % k, n % k
    return (m - r) * (n - s) * (m - k + r) * (n - k + s) // (4 * k * k)

if __name__ == "__main__":
    m, k, nmax = map(int, sys.argv[1:4]); limit = float(sys.argv[4]) if len(sys.argv) > 4 else 1e6
    M = Modell(m, k); aus = f"exakt_{m}_{k}.jsonl"; nu = {1: 0}; T0 = time.time()
    if os.path.exists(aus):
        for l in open(aus): r = json.loads(l); nu[r["n"]] = r["nu"]
    for n in range(2, nmax + 1):
        if n in nu: continue
        t = 0 if n == 2 else -(-n * nu[n - 1] // (n - 2)); t0 = time.time(); leer = []; start = t; nur_relax = []
        while True:
            rest = limit - (time.time() - T0)
            if rest <= 0: print("Zeitlimit"); sys.exit()
            try: out = subprocess.run(["./enum2", str(M.N), str(len(M.G)), str(n), str(t), M.pre], capture_output=True, text=True, timeout=rest).stdout
            except subprocess.TimeoutExpired: print("Zeitlimit bei n", n, "t", t); sys.exit()
            zl = [int(z.split(": ")[1].split()[0]) for z in out.splitlines() if z.startswith("n=") and "Klassen" in z]
            if "keine Menge" in out: leer.append(t); t += 1; continue
            if "ERGEBNIS" not in out: print("Abbruch in enum2", out[-300:]); sys.exit()
            Z = np.fromfile(f"{M.pre}_klassen_{n}.bin", dtype=np.uint16).reshape(-1, n); gut = None; nk = 0
            for z in (Z if len(Z) < 20000 else Z[:: len(Z) // 20000]):
                cnt = np.bincount(z, minlength=M.N); fo = M.ordnung(cnt)
                if fo is not None:
                    nk += 1
                    if gut is None: gut = (cnt, fo)
            if gut is None: nur_relax.append((t, len(Z))); t += 1; continue
            break
        ges, spine = M.zaehle(*gut); assert ges == t, (ges, t)
        nu[n] = ges
        r = {"m": m, "n": n, "k": k, "nu": ges, "satz6": satz6(m, n, k), "zaehlschranke": start, "ausgeschlossen": leer, "nur_relaxiert": nur_relax, "klassen": len(Z), "spine": spine, "typen": {M.name(int(q)): int(gut[0][q]) for q in np.flatnonzero(gut[0])}, "groesste_liste": max(zl), "sekunden": round(time.time() - t0, 1)}
        with open(aus, "a") as f: f.write(json.dumps(r) + "\n")
        print(n, "nu", ges, "| Satz 6", r["satz6"], "| Zaehlschranke", start, "| Klassen", len(Z), "| groesste Liste", max(zl), "|", r["sekunden"], "s", flush=True)
