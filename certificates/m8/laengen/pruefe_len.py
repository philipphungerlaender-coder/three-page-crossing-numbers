"""Pruefung der Schranken fuer Listen ohne gutes Tripel mit 4 bis 15 Typen (m = 8) und fuer Listen mit acht Typen bei m = 5, ohne Lean, in ganzen Zahlen. Aufruf: python3 pruefe_len.py <Ordner BookCrossing/K8> [N456 N7 ... N15 Eight]
Liest Opt.lean, die Lean-Dateien in den Ordnern Len/N... und K5/Eight und rechnet nach:
  (1) das Zertifikat fuer alle Typen: P(x,x) + mu Omega(x,x) <= q(x), alle Schlupfwerte sind nicht negativ, und in einer Liste mit zu wenig Kreuzungen gibt es einen Typ (die Wurzel) mit kleiner Schlupfsumme
  (2) jede Folge ist bis auf eine Vertauschung der Seiten eine der aufgefuehrten Wurzeln. Fuer jede Wurzel sind entweder alle Schlupfwerte zu gross, oder alle Typen mit kleinem Schlupf liegen in einer Menge
  (3) fuer jede Menge hat jede Liste mit n Typen aus der Menge zu viele Kreuzungen (Zertifikat ohne Wurzel), oder jede Liste mit dieser Wurzel und n - 1 Typen aus der Menge (Zertifikat mit Wurzel, eventuell mit zwei oder mehr Faellen:
      alle uebrigen Typen liegen in einer kleineren Menge, oder mindestens einer liegt nicht darin)
  (4) m = 5: fuer jede Folge der Wurzel hat jede Liste aus acht Typen mindestens 11 Kreuzungen
Alle Kreuzungszahlen werden aus der Lage der Knoten berechnet, und die Schranken werden mit der Tabelle in Low.lean verglichen. Der Schluss auf K_{8,n} steht in pruefe_k8.py."""
import re, sys, time, itertools, os, glob
import numpy as np
ordner = sys.argv[1]; lies = lambda *n: open(os.path.join(ordner, *n) + ".lean", encoding="utf-8").read(); t0 = time.time()
def kreuzt(a, b, c, d): a, b = min(a, b), max(a, b); return (a < c < b) != (a < d < b)
class Typen:
    """Kreuzungszahlen fuer m Knoten a_0, ..., a_(m-1) auf einem Kreis; ein Typ ist eine Luecke und eine Folge von Seiten, gezaehlt von der eigenen Luecke aus"""
    def __init__(s, m):
        s.m, s.n3 = m, 3 ** m; s.dig = (np.arange(s.n3)[:, None] // 3 ** np.arange(m)) % 3; s.mask = np.stack([((s.dig == p) << np.arange(m)).sum(1) for p in range(3)], 1); bits = (np.arange(2 ** m)[:, None] >> np.arange(m)) & 1; s.CS = np.stack([bits @ s.paare(d) @ bits.T for d in range(m)]); s.rev = s.dig[:, ::-1] @ 3 ** np.arange(m)
    def paare(s, d):
        """X[i,j] = 1, wenn die Kanten x-a_i und y-a_j auf derselben Seite kreuzen; x liegt vor a_0, y im Abstand d (bei d = 0 gleich hinter x)"""
        ax = [2 * k + 1.0 for k in range(s.m)]; x = 0.0; y = 2 * d + 0.5 if d else 0.5; X = np.zeros((s.m, s.m), np.int64)
        for i in range(s.m):
            for j in range(s.m):
                k = (d + j) % s.m
                if k != i: X[i, j] = kreuzt(x, ax[i], y, ax[k])
        return X
    def C(s, d, f, g):
        """Kreuzungszahlen der Typen 0|f (Zeilen) und d|g (Spalten); in derselben Luecke die bessere Reihenfolge"""
        w = lambda d, f, g: sum(s.CS[d][np.ix_(s.mask[f, p], s.mask[g, p])] for p in range(3)); return np.minimum(w(0, f, g), w(0, g, f).T) if d == 0 else w(d, f, g)
    def matrix(s, E, E2=None):
        """alle Paare zweier Listen von Typen; E[d]: Folgen im Abstand d"""
        E2 = E if E2 is None else E2; return np.block([[s.C((d2 - d) % s.m, np.array(a, int), np.array(b, int)) for d2, b in enumerate(E2)] for d, a in enumerate(E)]).astype(np.int64)
def feld(x, bit, laenge):
    x = int(x, 16) if isinstance(x, str) else x; assert x < 1 << (bit * laenge); b = np.unpackbits(np.frombuffer(x.to_bytes((bit * laenge + 7) // 8, "little"), np.uint8), bitorder="little")[:bit * laenge].reshape(laenge, bit); return b.astype(np.int64) @ (1 << np.arange(bit, dtype=np.int64))
def gepackt(text, N):
    """wide2 v t l 0 0x... oder Nat.mul q (wide2 ...)"""
    r = re.fullmatch(r"(?:Nat\.mul (\d+) \()?wide2 (\d+) (\d+) (\d+) 0 (0x[0-9a-f]+)\)?", text.strip()); return int(r.group(1) or 1) * feld(r.group(5), int(r.group(2)), N)
def lokale(text, art):
    """alle Zertifikate in einer Datei: Name -> Felder"""
    aus = {}
    for name, rumpf in re.findall(r"^noncomputable def (\w+) : %s where\n(.*?)(?=^theorem|^noncomputable|^/--|^end|^def)" % art, text, re.M | re.S):
        f = {a: c.strip() for a, c in re.findall(r"^  (\w+) := (.*?)(?=^  \w+ :=|\Z)", rumpf, re.M | re.S)}; N = int(f["N"]); e = {k: int(f[k]) for k in ("n", "N", "K", "k", "B", "oh")}; e["Etext"] = re.search(r"^noncomputable def %s : List \(List Nat\) := (.*)$" % f["E"], text, re.M).group(1) if re.fullmatch(r"t\d+", f["E"]) else f["E"]; e["O"] = eval(f["O"]); e["h"] = gepackt(f["H"], N) - e["oh"]
        e["G"] = [(int(g), gepackt(x, N) - int(o), int(a), int(b)) for g, o, v, x, a, b in re.findall(r"⟨(\d+), (\d+), (\d+), (.*?), (-?\d+), (-?\d+)⟩", f["G"])]; e["P"] = [(gepackt(a, N), gepackt(b, N), int(k)) for a, b, k in re.findall(r"⟨(wide2.*?), (Nat\.mul.*?\)|wide2.*?), (\d+)⟩", f["P"])]; assert e["k"] == 0 and f["T"] == "0" and len(e["G"]) == f["G"].count("⟨") and len(e["P"]) == f["P"].count("⟨"); aus[name] = e
    return aus
def pruefe_lokal(T, e, B, wurzel=None, C=None):
    """Zertifikat e fuer Listen aus e['n'] Typen der Menge E (mit Wurzel: zusaetzlich zur Wurzel): mehr als B Kreuzungen"""
    E = e["E"]; N = sum(map(len, E)); assert N == e["N"] and e["O"] == [sum(map(len, E[:d])) for d in range(T.m)]; n, K = e["n"], e["K"]; C = T.matrix(E) if C is None else C; F = np.zeros((N, N)); lin = np.zeros(N, np.int64); Gab = 0
    for g, x, a, b in e["G"]: assert g > 0 and a - b in (0, 1); F += g * np.outer(x.astype(float), x); lin += g * (a + b) * x; Gab += g * a * b
    for a, u, k in e["P"]: assert (a >= 0).all() and (u >= 0).all(); F += np.outer(a.astype(float), u) + np.outer(u.astype(float), a); lin -= 2 * k * u
    assert np.abs(F).max() < 2 ** 52 and K * 64 < 2 ** 52; F = np.rint(F).astype(np.int64); h = e["h"]; assert (F + h[:, None] + h[None] <= K * C).all()
    C0 = np.zeros(N, np.int64) if wurzel is None else T.matrix([[wurzel]] + [[]] * (T.m - 1), E)[0]; assert (np.diag(F) + lin + e["B"] <= 2 * (n - 1) * h + 2 * K * C0).all(); assert 2 * K * B + Gab < e["B"] * n
class Acht(Typen):
    def __init__(s):
        super().__init__(8); O = [tuple(map(int, z)) for z in re.findall(r"⟨(\d+), (\d+), (\d+), (\d+)⟩", lies("Opt"))]; s.cl = {}
        for c, g, k, p in O:
            for l in range(8): s.cl[l, c] = (((l - g) % 8) * 6 + k, p)
        assert len(s.cl) == 576; s.opt = np.array(sorted({z[0] for z in O})); s.bild = [np.array(q)[s.dig] @ 3 ** np.arange(8) for q in itertools.permutations(range(3))]
    def omega(s, f, d):
        """Omega(0|f, d|g) fuer alle g"""
        z = np.zeros(s.n3, np.int64); a = s.cl.get((0, int(f)))
        if a is not None:
            for c in s.opt:
                b = s.cl.get((d % 8, int(c)))
                if b is not None and b[0] == a[0]: z[c] = 1 if a[1] == b[1] else -1
        return z
def global_(T, name):
    """Zertifikat fuer alle Typen; liefert die Schlupfzeilen einer Wurzel als Funktion"""
    d, s = lies("Len", name, "Data"), lies("Len", name, "Cert"); f = {a: int(c) for a, c in re.findall(r"^  (v|M|mu|u|w|k|c) := (\d+)$", s, re.M)}; v = f["v"]; V = []
    for nr in range(d.count("def f")): r = re.findall(r"^  \| \w+ => (0x[0-9a-f]+)$", re.search(r"def f%d .*?(?=^def)" % nr, d, re.M | re.S).group(0), re.M); assert len(r) == 8; V.append(np.stack([feld(x, v, T.n3) - 2 ** (v - 1) for x in r]))
    fam = re.search(r"fam := \[(.*)\]", s).group(1); assert fam == ", ".join("w1 %d %d f%d, w2 %d %d f%d" % (v, f["c"] + 1, k, v, f["c"] + 1, k) for k in range(len(V))); V = V + [np.stack([x[(8 - g) % 8][T.rev] for g in range(8)]) for x in V]
    q = f["u"] * feld(re.search(r"def qs : Nat := (0x[0-9a-f]+)", d).group(1), f["w"], T.n3); Y = np.concatenate([np.stack([x[:, b] for b in T.bild], 2) for x in V], 2).astype(float); assert (Y ** 2).sum(2).sum(0).max() < 2 ** 52
    P0 = np.rint((Y ** 2).sum(2).sum(0)).astype(np.int64); al = np.arange(T.n3)
    for c in T.opt: P0[c] += f["mu"] * T.omega(c, 0)[c]
    assert (P0 <= q).all()   # Diagonale
    Z = np.concatenate([Y[g] for g in range(8)], 1)
    def zeile(c): return np.stack([f["M"] * T.C(d, np.array([c]), al)[0] - np.rint(np.concatenate([Y[(g + d) % 8] for g in range(8)], 1) @ Z[c]).astype(np.int64) - f["mu"] * T.omega(c, d) for d in range(8)]), q[c] + q[None]
    return f, zeile
def pruefe_faelle(T, S, ME, FA, kette, B, w, C, lage):
    """mehrere Faelle fuer dieselbe Liste: Jeder Fall verlangt mindestens k Elemente in einer Menge oder in ihrem Komplement. Zusammen decken die Faelle alle Anzahlen ab."""
    e0 = S[kette[0]]; n1 = e0["n"]; paare = [(d, c) for d in range(8) for c in e0["E"][d]]; mengen = sorted({a for x in kette for a, _ in FA[x]}); drin = {a: np.array([c in m_[d] for m_ in [[set(z) for z in ME[a]]] for d, c in paare]) for a in mengen}
    stufen = {a: {0} for a in mengen}   # Anzahlen, bei denen sich eine Bedingung aendert; dazwischen aendert sich nichts
    for x in kette:
        for (_, _, k), (m_, neg) in zip(S[x]["P"], FA[x]): assert 0 <= k <= n1; stufen[m_].add(n1 - k + 1 if neg else k)
    zahl = np.stack([z.ravel() for z in np.meshgrid(*[sorted(z for z in stufen[a] if z <= n1) for a in mengen], indexing="ij")]); offen = np.ones(zahl.shape[1], bool)
    for x in kette:
        e = S[x]; assert e["E"] == e0["E"] and len(e["P"]) == len(FA[x]); pruefe_lokal(T, e, B, w, C); erfuellt = np.ones(zahl.shape[1], bool)
        for (a, u, k), (m_, neg) in zip(e["P"], FA[x]): assert (a[~drin[m_] if neg else drin[m_]] >= 1).all(); z = zahl[mengen.index(m_)]; erfuellt &= (n1 - z if neg else z) >= k
        offen &= ~erfuellt
    assert not offen.any(); return len(kette)
def laenge(T, name):
    f, zeile = global_(T, name); s = lies("Len", name, "Cert"); num = {int(z[0]): tuple(map(int, z)) for z in re.findall(r"FC\.Num E (\d+) (\d+) (\d+) 1 (\d+) (\d+) (\d+) :=", s)}
    for n, B, a, l0, l1, l2 in num.values(): W = 2 * a * f["M"] * B - a * l0 * n * (n - 1); assert a == 2 * (n - 1) and l0 <= l1 and W < n * a * (l1 - l0) and W < n * (n - 1) * a * (l2 - l0)
    R = "\n".join(lies("Len", name, "R%d" % i) for i in range(len(glob.glob(os.path.join(ordner, "Len", name, "R*.lean"))))); S = {}
    ME, FA = {}, {}   # Mengen und Bedingungen der Faelle
    for i in range(len(glob.glob(os.path.join(ordner, "Len", name, "S*.lean")))):
        text = lies("Len", name, "S%d" % i); S.update(lokale(text, "LocC"))
        for a, b in re.findall(r"^noncomputable def (m\d+_\d+) : List \(List Nat\) := (.*)$", text, re.M): ME[a] = eval(b)
        for a, b, c in re.findall(r"^theorem k(\w+) : s(\w+)\.cnT \[(.*?)\] = true", text, re.M): assert a == b; FA["s" + a] = [(x, y == "true") for x, y in re.findall(r"\((m\d+_\d+), (true|false)\)", c)]
    for e in S.values(): e["E"] = eval(e["Etext"])
    erg = {}; gesehen = []; fertig = set(); st = dict(tot=0, Menge=0, Wurzel=0)
    def El(e, mi, g): return [int(T.rev[c]) for c in e["E"][(8 - g) % 8]] if mi else e["E"][g]
    for i, mitte, eintr in re.findall(r"^def q(\d+) : List RI := \[(.*?)\](?:\.map fun c => ⟨c, \[(.*?)\], \[\]⟩)?$", R, re.M):
        if eintr: ein = [(int(c), eintr, "") for c in mitte.split(", ")]
        else: ein = re.findall(r"⟨(\d+), \[(.*?)\], \[(.*?)\]⟩", mitte); ein = [(int(c), z, es) for c, z, es in ein]; assert len(ein) == mitte.count("⟨")
        menge = re.search(r"theorem r%s : E\.rootsT (?:\(s(\d+)\.El (true|false)\)|\(fun _ => \[\]\)) q%s = true" % (i, i), R); g_ = re.findall(r"theorem g(?:\d+_)?%s : .*?FC\.Gd E \((\d+), 1, (\d+)\) (\d+) (\d+) c := (.*?)(?=^def|^theorem|^/--)" % i, R, re.M | re.S)
        for a, l0, n, B, beweis in g_:
            n = int(n); N = num[n]; assert N[1] == int(B) and N[2] == int(a) and N[3] == int(l0); erg.setdefault(n, [])
            for c, z, es in ein:
                G, Q = zeile(c); s_ = lambda l: N[2] * (G - l) - Q; assert (s_(N[3]) >= 0).all(); erg[n].append(c)
                if menge.group(1) is None: assert "gd_dead" in beweis and (s_(N[5]) >= 0).all(); st["tot"] += 1; continue
                nm, mi = "s" + menge.group(1), menge.group(2) == "true"; g = int(re.fullmatch(r"\(\(%d, 1, %d\), (\d+)\)" % (N[2], N[4]), es).group(1)); klein = s_(N[4]) < 0
                for d in range(8): innen = np.zeros(T.n3, bool); innen[El(S[nm], mi, (g + d) % 8)] = True; assert not (klein[d] & ~innen).any()
                if "gd_set" in beweis: assert c in El(S[nm], mi, g) and S[nm]["n"] == n; fertig.add((nm, None)); st["Menge"] += 1
                else: assert "gd_root" in beweis and g == 0 and S[nm]["n"] == n - 1; fertig.add((nm, int(T.rev[c]) if mi else c)); st["Wurzel"] += 1
    for n, N in num.items():
        ab = np.zeros(T.n3, bool)
        for b in T.bild: ab[b[np.array(erg[n])]] = True
        assert ab.all()   # jede Folge ist Bild einer Wurzel
    benutzt = set(); faelle = 0; gr = []
    for nm, w in sorted(fertig, key=str):
        B = list(num.values())[0][1]; kette = [nm] + sorted((x for x in S if x.startswith(nm + "k")), key=lambda x: int(x.split("k")[1])); C = T.matrix(S[nm]["E"]); lage = {(d, c): i for i, (d, c) in enumerate((d, c) for d in range(8) for c in S[nm]["E"][d])}; assert w is not None or len(kette) == 1; gr.append(len(C))
        if nm in FA: faelle += pruefe_faelle(T, S, ME, FA, kette, B, w, C, lage); benutzt.update(kette); continue
        for j, x in enumerate(kette):
            e = S[x]; ix = [lage[d, c] for d in range(8) for c in e["E"][d]]; pruefe_lokal(T, e, B, w, C[np.ix_(ix, ix)]); benutzt.add(x); faelle += 1
            if j + 1 < len(kette):   # Fall: mindestens ein Typ nicht in der naechsten Menge
                e2 = S[kette[j + 1]]; (a, u, k), = e["P"]; assert k == 1 and all(c in e2["E"][d] or a[i] >= 1 for i, (d, c) in enumerate((d, c) for d in range(8) for c in e["E"][d]))
            else: assert not e["P"]
    tab = [int(x) for x in re.search(r"def tab : List Int := \[([^\]]*)\]", lies("Low")).group(1).split(",")]; assert all(tab[n] <= 6 * (N[1] + 1) - 7 * n * n + 21 * n for n, N in num.items())   # Tabelle in Low.lean
    assert benutzt == set(S); print("%s: n = %s, Schranken %s; Wurzeln %s; %d Mengen mit zusammen %d und hoechstens %d Typen, %d Zertifikate, %.0f s" % (name, list(num), [N[1] for N in num.values()], st, len(gr), sum(gr), max(gr, default=0), faelle, time.time() - t0), flush=True)
def acht():
    T = Typen(5); s = open(os.path.join(ordner, "..", "K5", "Eight", "Data.lean"), encoding="utf-8").read(); L = lokale(s, "Loc5"); certs = [(int(r), nm) for r, nm in re.findall(r"\((\d+), (l\d+)\)", re.search(r"def certs : .*? := \[(.*?)\]$", s, re.M).group(1))]; rt = [(int(a), int(b), c == "true") for a, b, c in re.findall(r"\((\d+), (\d+), (true|false)\)", re.search(r"def rt : .*? := \[(.*?)\]$", s, re.M).group(1))]
    assert len(rt) == 243 and set(L) == {nm for _, nm in certs}; E = [list(range(243))] * 5; C = T.matrix(E); tr = {True: [1, 0, 2], False: [0, 2, 1]}; wrd = [[], [True], [False], [True, False], [False, True], [True, False, True]]
    for r, nm in certs: assert L[nm]["Etext"] == "E5" and L[nm]["n"] == 7 and not L[nm]["P"]; L[nm]["E"] = E; pruefe_lokal(T, L[nm], 10, r, C)
    for c in range(243):
        j, w, mi = rt[c]; f = [int(z) for z in T.dig[T.rev[c] if mi else c]]
        for b in wrd[w]: f = [tr[b][z] for z in f]
        assert sum(z * 3 ** i for i, z in enumerate(f)) == certs[j][0]
    print("K_{5,8}: jede Liste mit acht Typen hat mindestens 11 Kreuzungen, %d Zertifikate, %.0f s" % (len(certs), time.time() - t0), flush=True)
if __name__ == "__main__":
    T = Acht(); alle = sorted((os.path.basename(p) for p in glob.glob(os.path.join(ordner, "Len", "N*"))), key=lambda x: (x != "N456", int(x[1:]))) + ["Eight"]
    for x in sys.argv[2:] or alle: acht() if x == "Eight" else laenge(T, x)
    print("alles in Ordnung")
