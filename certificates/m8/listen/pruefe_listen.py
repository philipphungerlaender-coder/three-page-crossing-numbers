"""Pruefung der Schranken fuer Listen ohne gutes Tripel mit 16 bis 38 Typen (m = 8) ohne Lean, in ganzen Zahlen. Aufruf: python3 pruefe_listen.py <Ordner BookCrossing/K8> [Small Small1]
Liest Opt.lean und die Lean-Dateien in den Ordnern Small (23 bis 38 Typen) und Small1 (16 bis 22) und rechnet je Ordner nach (Listen mit 4 bis 15 Typen: laengen/pruefe_len.py):
  (1) die Menge D der Folgen ist unter Vertauschungen der Seiten und unter der Spiegelung abgeschlossen, jede Folge aus D ist Bild eines Vertreters; die Menge zu Small ist in der zu Small1 enthalten
  (2) das Zertifikat Sep fuer alle Typen: Schranken fuer alle Listen und fuer Listen mit mindestens einem Typ ausserhalb von D
  (3) die Zertifikate E.. fuer Typen aus D: In einer Liste mit zu wenig Kreuzungen gibt es einen Typ (die Wurzel), zu dem alle uebrigen passen. Fuer jeden Vertreter als Wurzel ist entweder jeder Schlupf zu gross,
      oder die uebrigen Typen stehen in einer kurzen Liste. Dafuer gibt es einen Binaerbaum von Faellen (hoechstens k Elemente in einer Menge A oder mindestens k + 1) und fuer jeden Fall ein lokales Zertifikat.
      Es benutzt Quadrate, Produkte (z + a)(z + a - 1) >= 0 fuer ganze Zahlen z und Produkte (Anzahl in A - k) * u >= 0 mit u >= 0
  (4) die Tabelle tab in Low.lean
Der Schluss von der Tabelle auf K_{8,n} steht in pruefe_k8.py."""
import re, sys, time, itertools, os, glob
import numpy as np
ordner = sys.argv[1]; lies = lambda *n: open(os.path.join(ordner, *n) + ".lean", encoding="utf-8").read(); m = 8; N2, N3 = 2 ** m, 3 ** m; t0 = time.time()
dig = (np.arange(N3)[:, None] // 3 ** np.arange(m)) % 3; masken = np.stack([((dig == p) << np.arange(m)).sum(1) for p in range(3)], 1); pot = 3 ** np.arange(m); al = np.arange(N3)

# ---------- Kreuzungen, direkt aus der Lage auf dem Kreis ----------
def kreuzt(a, b, c, d): a, b = min(a, b), max(a, b); return (a < c < b) != (a < d < b)
def paare(d):
    """X[i,j] = 1, wenn die Kanten x-a_i und y-a_j auf derselben Seite kreuzen; x liegt vor a_0, y im Abstand d (bei d = 0 gleich hinter x); i, j zaehlen von der eigenen Luecke aus"""
    ax = [2 * k + 1.0 for k in range(m)]; x = 0.0; y = 2 * d + 0.5 if d else 0.5; X = np.zeros((m, m), np.int64)
    for i in range(m):
        for j in range(m):
            k = (d + j) % m
            if k != i: X[i, j] = kreuzt(x, ax[i], y, ax[k])
    return X
bits = (np.arange(N2)[:, None] >> np.arange(m)) & 1; CS = np.stack([bits @ paare(d) @ bits.T for d in range(m)])
def C(d, f, g):
    """Kreuzungszahl der Typen 0|f und d|g; in derselben Luecke die bessere Reihenfolge"""
    w = lambda d, f, g: sum(CS[d, masken[f, p], masken[g, p]] for p in range(3)); return np.where(d == 0, np.minimum(w(0, f, g), w(0, g, f)), w(d, f, g))

# ---------- Daten ----------
def feld(text, bit, laenge):
    x = int(text, 16) if isinstance(text, str) else text; assert x < 1 << (bit * laenge); b = np.unpackbits(np.frombuffer(x.to_bytes((bit * laenge + 7) // 8, "little"), np.uint8), bitorder="little")[:bit * laenge].reshape(laenge, bit); return b.astype(np.int64) @ (1 << np.arange(bit, dtype=np.int64))
def zahl(text, name): return re.search(r"def %s : Nat := (0x[0-9a-f]+)" % name, text).group(1)
def felder(text): return {a: c.strip() for a, c in re.findall(r"^  (\w+) := (.*)$", text, re.M)}
O = [tuple(map(int, z)) for z in re.findall(r"⟨(\d+), (\d+), (\d+), (\d+)⟩", lies("Opt"))]; cl = {}
for c, g, k, p in O:
    for l in range(m): cl[l, c] = (((l - g) % m) * 6 + k, p)
assert len(cl) == 576
def W(d, c, c2): a, b = cl.get((0, c)), cl.get((d % m, c2)); return 0 if a is None or b is None or a[0] != b[0] else (1 if a[1] == b[1] else -1)
optc = sorted({c for c, _, _, _ in O}); po = {c: i for i, c in enumerate(optc)}; Wo = np.array([[[W(d, a, b) for b in optc] for a in optc] for d in range(m)], np.int64)
perm = [np.array(s) for s in itertools.permutations(range(3))]; bild = np.stack([s[dig] @ pot for s in perm]); spiegel = dig[:, ::-1] @ pot

def form(V, zeile, spalte):
    """P(0|f, d|g) fuer f in zeile, g in spalte und alle d; V[g, f, k]: Werte der Funktionen (mit Spiegelbildern)"""
    Y = np.concatenate([V[:, b, :] for b in bild], 2).astype(np.float64); assert (np.abs(Y).max() ** 2) * m * Y.shape[2] < 2 ** 52
    A = np.concatenate([Y[g][zeile] for g in range(m)], 1)
    for d in range(m): yield d, np.rint(A @ np.concatenate([Y[(g + d) % m][spalte] for g in range(m)], 1).T).astype(np.int64)
def cluster(d, T, zeile, spalte, mu):
    iz = [i for i, c in enumerate(zeile) if int(c) in po]; js = [j for j, c in enumerate(spalte) if int(c) in po]
    if iz and js: T[np.ix_(iz, js)] -= mu * Wo[d][np.ix_([po[int(zeile[i])] for i in iz], [po[int(spalte[j])] for j in js])]
def diagonale(V, q, alle, mu):
    Y = np.concatenate([V[:, b, :] for b in bild], 2); P = (Y ** 2).sum(2).sum(0)[alle]
    for i, c in enumerate(alle):
        if int(c) in po: P[i] += mu * Wo[0][po[int(c)], po[int(c)]]
    assert (P <= q).all()
auf = lambda a, b: -(-a // b)

# ---------- (3) Zertifikate fuer Typen aus D ----------
def liste(text): return eval(text)
def wdn(text, N):
    if text.strip() == "0": return np.zeros(N, np.int64)
    a = text.split(); assert a[0] == "wdn" and int(a[3]) == N; return feld(a[4], int(a[1]), N)
def ziffern(text, N):
    """Zahl in der Form wide2 v t d 0 0x...: N Ziffern mit je v Bits"""
    if text.strip() == "0": return np.zeros(N, np.int64)
    a = text.split(); assert a[0] == "wide2" and a[4] == "0" and 2 ** int(a[3]) >= N and int(a[1]) <= int(a[2]); return feld(a[5], int(a[1]), N)
def gruppe(t, i):
    """Ende der Klammer, die an der Stelle i beginnt"""
    auf_ = 0
    for z in re.finditer(r"[()]", t[i:]):
        auf_ += 1 if z.group() == "(" else -1
        if auf_ == 0: return i + z.start()
NAMEN = {}     # benannte Mengen der gerade gelesenen Datei
def menge(text):
    """Menge von Paaren (Abstand, Folge): sD d, sL d [...], sA [[...], ...] oder ein Name dafuer"""
    text = NAMEN.get(text.strip(), text.strip()); a = text[1:-1] if text[0] == "(" else text
    if a.startswith("sD "): d0 = int(a[3:]); return lambda d, c: d == d0
    if a.startswith("sL "): d0, l = a[3:].split(" ", 1); d0 = int(d0); l = set(liste(l)); return lambda d, c: d == d0 and c in l
    assert a.startswith("sA "); l = [set(x) for x in liste(a[3:])]; return lambda d, c: d < len(l) and c in l[d]
def baum(t):
    """Faelle eines Beweistextes: (Name des Zertifikats, gespiegelt?, [(Menge, im Komplement?, Mindestzahl)])"""
    t = t.strip()
    if t.startswith("DC.bad_leaf"): return [(re.search(r"\(L := (l\d+_\d+)\)", t).group(1), re.search(r"\(L := l\d+_\d+\) (true|false)", t).group(1) == "true", [])]
    assert t.startswith("(cnt_split "); e = gruppe(t, 0); j = gruppe(t, 11) if t[11] == "(" else t.index(" ", 11) - 1; A = menge(t[11:j + 1]); k, k2 = map(int, t[j + 1:].split()[:2]); aus = []; assert t[e + 1:].startswith(".elim"); i = t.index("(fun", e)
    ENTW.add(k + k2 + 1)
    for kompl, anz in ((True, k2), (False, k + 1)):
        f = gruppe(t, i); innen_ = t[i + 1:f]; aus += [(nm, mi, [(A, kompl, anz)] + bed) for nm, mi, bed in baum(innen_[innen_.index("=>") + 2:])]; i = t.find("(fun", f)
    return aus
ENTW = set()   # Werte k + k' + 1 aller Verzweigungen, muessen gleich n sein
def faelle(verz, n):
    """je Wurzel (Nummer des Vertreters): fehlender Teil der Gruppe (None: alle Listen) -> Faelle"""
    aus = {}; ENTW.clear()
    for p in glob.glob(os.path.join(verz, "Bad%d_*.lean" % n)):
        t = open(p, encoding="utf-8").read(); NAMEN.clear(); NAMEN.update(re.findall(r"^noncomputable def (m[\d_]+) : Nat → Nat → Bool := (.*)$", t, re.M)); st = [x.start() for x in re.finditer(r"^theorem b\d+_\d+ ", t, re.M)] + [t.rindex("\nend ")]
        for a, b in zip(st, st[1:]):
            x = t[a:b]; o = int(re.match(r"theorem b\d+_(\d+) ", x).group(1))
            if "DC.bad_split" in x: aus[o] = {int(p): baum(y) for p, y in re.findall(r"\n  \| (\d+), _, hne, hEx => (.*?)(?=\n  \| \d+, _, hne|\)\s*\Z)", x, re.S) if not y.startswith("absurd")}
            else: aus[o] = {None: baum(x[x.index("=>") + 2:])}
    assert ENTW <= {n}; return aus
def lokale(verz):
    """lokale Zertifikate und die Wurzeln, fuer die sie verwendet werden"""
    L, Rr = {}, []
    for p in glob.glob(os.path.join(verz, "L*.lean")):
        t = open(p, encoding="utf-8").read()
        for name, b in re.findall(r"noncomputable def (l\d+_\d+) : LocC where\n((?:  .*\n)+)", t):
            f = {a: c.strip() for a, c in re.findall(r"^  (\w+) := ((?:.*)(?:\n    .*)*)", b, re.M)}; N = int(f["N"]); W2 = r"(wide2 \d+ \d+ \d+ 0 0x[0-9a-f]+)"
            G = [(int(g), int(o), ziffern(x, N) - int(o), int(a_), int(b_)) for g, o, x, a_, b_ in re.findall(r"⟨(\d+), (\d+), \d+, " + W2 + r", (-?\d+), (-?\d+)⟩", f["G"])]; assert len(G) == f["G"].count("⟨"); Pr = [(ziffern(x, N), ziffern(y, N), int(k_)) for x, y, k_ in re.findall(r"⟨" + W2 + ", " + W2 + r", (\d+)⟩", f["P"])]; assert len(Pr) == f["P"].count("⟨")
            E = liste(f["E"]); L[name] = dict(n=int(f["n"]), N=N, K=int(f["K"]), k=int(f["k"]), B=int(f["B"]), typ=[(d, c) for d in range(m) for c in E[d]], tau=ziffern(f["T"], N), h=ziffern(f["H"], N) - int(f["oh"]), G=G, P=Pr); assert len(L[name]["typ"]) == N
        for z in re.findall(r"def r(\d+)_\d+m? : DC.LR := ⟨\((\d+), 1, (\d+)\), \((\d+), 1, (\d+)\), (\d+), (l\d+_\d+)\.El (true|false), (.*?), l\d+_\d+\.Ol \w+, fun i => Nat.mul (\d+) ", t): Rr.append((int(z[0]), int(z[5]), z[6], z[7] == "true", [[] for _ in range(m)] if z[8] == "fun _ => []" else liste(re.search(r"\((\[.*\]) : List", z[8]).group(1)), int(z[9])))
    return L, Rr
innen = {}; statistik = {}; MENGEN = {}; zahl_l = 0; groesste = 0; GES = {}
def pruefe(INST):
    """(1) bis (3) fuer einen der Ordner"""
    global zahl_l, groesste
    klein = os.path.join(ordner, INST); B0 = lies(INST, "Base"); nD = int(re.search(r"\(Nat\.blt \(dgt 11 inv c\) (\d+)\)", lies(INST, "Sep", "Cert")).group(1)); code = feld(zahl(B0, "cds"), 13, nD); Q_ = nD // 6; D = np.zeros(N3, bool); D[code] = True; MENGEN[INST] = set(code.tolist())
    assert len(set(code.tolist())) == nD and all(D[b[code]].all() for b in bild) and D[spiegel[code]].all() and set(bild[:, code[:Q_]].ravel().tolist()) == set(code.tolist()); print(f"{INST}\n(1) Menge D: {nD} Folgen, {Q_} Vertreter, abgeschlossen: ok")
    # ---------- (2) Zertifikat fuer alle Typen ----------
    K = lies(INST, "Sep", "Cert"); DA = lies(INST, "Sep", "Data"); f = felder(K); v, w, M, mu, u = (int(f[a]) for a in ("v", "w", "M", "mu", "u")); fam = [x.split() for x in f["fam"].strip("[]").split(", ")]
    T_ = {n: np.stack([feld(t, v, N3) for t in re.findall(r"\| \w+ => (0x[0-9a-f]+)", r)]) - 2 ** (v - 1) for n, r in re.findall(r"def (\w+) : Nat → Nat\n((?:  \| \w+ => 0x[0-9a-f]+\n)+)", DA)}
    V = np.stack([T_[x[3]] if x[0] == "w1" else np.stack([T_[x[3]][-g % m][spiegel] for g in range(m)]) for x in fam], 2); q = u * feld(zahl(DA, "qs"), w, N3); diagonale(V, q, al, mu)
    S = [tuple(map(int, z)) for z in re.findall(r"\(\((\d+), 1, (\d+)\), \(\d+, 1, (\d+)\), \(\d+, 1, (\d+)\)\)", K[K.index("def S "):K.index("def R ")])]; R = np.array([int(x) for x in re.findall(r"\d+", K[K.index("def R "):K.index("def dm") if "def dm" in K[K.index("def R "):] else K.index("noncomputable def dm")].split(":=")[1].split("]")[0])]); assert set(bild[:, R].ravel().tolist()) == set(range(N3))
    kl = np.full((len(S), 3), 2 ** 62, np.int64)
    for d, P in form(V, R, al):
        T = M * C(d, R[:, None], al[None]) - P; cluster(d, T, R, al, mu); qq = q[R][:, None] + q[None]; art = (~D[R])[:, None].astype(int) + (~D)[None].astype(int)
        for i, (a, *_l) in enumerate(S):
            H = a * T - qq
            for k in range(3): kl[i, k] = min(kl[i, k], int(H[art == k].min()))
    alle, aussen = {}, {}
    for i, (a, l0, la, lb) in enumerate(S):
        n = a // 2 + 1; assert a == 2 * (n - 1) and kl[i, 0] >= a * l0 and kl[i, 1] >= a * la and kl[i, 2] >= a * lb and l0 <= la and 2 * (la - l0) <= n * (lb - l0); alle[n] = auf(l0 * n * (n - 1), 2 * M); aussen[n] = auf(l0 * n * (n - 1) + 2 * (la - l0) * (n - 1), 2 * M)
    print(f"(2) Sep: {len(fam)} Funktionen, Ungleichungen fuer alle Paare von Typen und n = {min(alle)} bis {max(alle)}: ok ({time.time() - t0:.0f} s)", flush=True)
    for verz in sorted(glob.glob(os.path.join(klein, "E*"))):
        name = os.path.basename(verz); f = felder(lies(INST, name, "Cert")); DA = lies(INST, name, "Data"); v, w, M, mu, u = (int(f[a]) for a in ("v", "w", "M", "mu", "u")); T_ = {}
        for x in re.findall(r"def (t\d+) : Nat", DA): Z = np.zeros((m, N3), np.int64); Z[:, code] = feld(zahl(DA, x), v, m * nD).reshape(nD, m).T - 2 ** (v - 1); T_[x] = Z
        fam = [x.split() for x in f["fam"].strip("[]").split(", ")]; V = np.stack([T_[x[3]] if x[0] == "DC.fA" else np.stack([T_[x[-1]][-g % m][spiegel] for g in range(m)]) for x in fam], 2); q = u * feld(zahl(DA, "qs"), w, nD); diagonale(V, q, code, mu)
        T = np.empty((Q_, m, nD), np.int64)
        for d, P in form(V, code[:Q_], code): X = M * C(d, code[:Q_, None], code[None]) - P; cluster(d, X, code[:Q_], code, mu); T[:, d] = X
        qq = (q[:Q_][:, None] + q[None])[:, None]; L, Rr = lokale(verz); gut = {}
        for nm, e in L.items():   # lokale Zertifikate
            d, c = np.array([t[0] for t in e["typ"]]), np.array([t[1] for t in e["typ"]]); KK = np.where(d[None] >= d[:, None], C((d[None] - d[:, None]) % m, c[:, None], c[None]), C((d[:, None] - d[None]) % m, c[None], c[:, None])); F = np.zeros((e["N"],) * 2, np.int64); li = np.zeros(e["N"], np.int64); ab = 0
            for g, o, x, a_, b_ in e["G"]: assert g > 0 and (a_ == b_ or a_ == b_ + 1); F += g * np.outer(x, x); li += g * (a_ + b_) * x; ab += g * a_ * b_
            for A_x, u_x, k_x in e["P"]: assert set(np.unique(A_x)) <= {0, 1} and (u_x >= 0).all(); F += np.outer(A_x, u_x) + np.outer(u_x, A_x); li -= 2 * k_x * u_x
            assert np.abs(F).max() < 2 ** 61 and (F + e["h"][:, None] + e["h"][None] <= e["K"] * KK).all(); e["ab"] = ab; e["rest"] = F.diagonal() + li + e["B"] - 2 * (e["n"] - 1) * e["h"] - 2 * e["k"] * e["tau"]; e["d"], e["c"] = d, c   # noch mit 2 K C(Wurzel, Typ) zu vergleichen
            zahl_l += 1; groesste = max(groesste, e["N"])
        A_ = lies(INST, name, "All")
        for n, B, a, l0 in re.findall(r"theorem low(\d+) .*? : (\d+) < pairs .*?\n.*?\(s0 := \((\d+), 1, (\d+)\)\)", A_):
            n, B, a, l0 = map(int, (n, B, a, l0)); assert a == 2 * (n - 1); H = a * T - qq - a * l0; assert H.min() >= 0; w_ = 2 * a * M * B - a * l0 * (n * n - n); mi = H.reshape(Q_, -1).min(1); leb = [i for i in range(Q_) if n * (n - 1) * int(mi[i]) <= w_]; je = {(r[1], r[2], r[3]): r for r in Rr if r[0] == n}; FA = faelle(verz, n); assert set(leb) <= set(FA); IX = {int(c): j for j, c in enumerate(code)}; zf = 0; zl = 0; gr = 0; zp = 0; zv = 0
            for i in leb:
                wo = {(int(d), int(code[j])) for d, j in zip(*np.nonzero(n * H[i] <= w_))}; teil = cl.get((0, int(code[i]))); offen = {None} if teil is None else {0, 1, 2} - {teil[1]}; gr = max(gr, len(wo)); assert set(FA[i]) in ({None}, offen)
                for fehlt, blaetter in FA[i].items():
                    soll = {t for t in wo if fehlt is None or cl.get(t) != (teil[0], fehlt)}; zl += 1
                    for b in blaetter:
                        nm, mi_, bed = b[:3]; e = L[nm]; _, _, _, _, Ex, Nu = je[i, nm, mi_]; c0 = int(spiegel[code[i]]) if mi_ else int(code[i]); typ = [((-d) % m, int(spiegel[c])) if mi_ else (d, c) for d, c in e["typ"]]; zf += 1; zv = max(zv, len(e["G"])); zp = max(zp, len(e["P"]))
                        assert e["n"] == n - 1 and (e["rest"] <= 2 * e["K"] * C(e["d"], np.full(e["N"], c0), e["c"])).all()
                        sl = np.array([H[i, d, IX[c]] for d, c in typ]); assert (Nu * e["tau"] <= sl).all() and 2 * e["k"] * w_ + n * Nu * (2 * e["K"] * B + e["ab"]) < n * Nu * e["B"] * e["n"]
                        rest = set(soll)
                        for A_, kompl, anz in bed:
                            if anz == n - 1: rest = {t for t in rest if A_(*t) != kompl}
                        assert rest <= set(typ); pr = [x for x in bed if x[2] != n - 1]; assert [x[2] for x in pr] == [x[2] for x in e["P"]]
                        for (A_, kompl, _), (a_x, _, _) in zip(pr, e["P"]): assert [int(A_(*t) != kompl) for t in typ] == a_x.tolist()
            statistik[INST, n] = dict(wurzeln=len(leb), listen=zl, faelle=zf, laengste=gr, funktionen=zv, mengen=zp)
            assert (INST, n) not in innen; innen[INST, n] = B + 1; print(f"    {name}, n = {n}: jede Liste aus D hat mindestens {B + 1} Kreuzungen, {len(leb)} Wurzeln mit kurzer Liste, {zf} Faelle ({time.time() - t0:.0f} s)", flush=True)
    for n in alle: GES.setdefault(n, []).append((alle[n], aussen[n], innen.get((INST, n))))
for INST in [x for x in ("Small", "Small1") if os.path.isdir(os.path.join(ordner, x)) and (len(sys.argv) < 3 or x in sys.argv[2:])]: pruefe(INST)
print(f"(3) {zahl_l} lokale Zertifikate, laengste Liste {groesste} Typen: ok")
if len(MENGEN) == 2: assert MENGEN["Small"] < MENGEN["Small1"]; print(f"(1) die Menge mit {len(MENGEN['Small'])} Folgen ist in der mit {len(MENGEN['Small1'])} enthalten: ok")

# ---------- (4) Tabelle ----------
print("    Statistik:", statistik)
if len(sys.argv) > 2: sys.exit()
tab = [int(x) for x in re.search(r"def tab : List Int := \[([^\]]*)\]", lies("Low")).group(1).split(",")]; E6 = lambda n, c: 6 * c - 7 * n * n + 21 * n; aus = {}
for n in range(16, 39): c = max(max(x, min(y, z) if z else 0) for x, y, z in GES[n]); aus[n] = E6(n, c); assert aus[n] >= tab[n], (n, aus[n], tab[n])
print("(4) Tabelle: ok,", aus); print(f"alles bestaetigt ({time.time() - t0:.0f} s)")
