"""Formeln aus den beiden Abschnitten ueber grosse m und n gegen direktes Nachzaehlen (nur Python, rund 40 Sekunden).
1. Delta(Q) fuer vier Knoten ohne vertauschtes Paar und ohne falsche Kante zwischen gegenueberliegenden Klassen (alle Faelle)
2. Delta(Q) fuer vier Knoten mit einem vertauschten Paar (die Werte im Absatz "Inverted pairs")
3. die genaue Formel fuer c samt V(e), epsilon(e,e') und den Woertern an zufaelligen Zeichnungen mit allen Resten von m und n
4. die untere Schranke fuer c durch die speziellen Kanten an den beiden Ecken an zufaelligen Zeichnungen, mit beliebigen Klassengroessen von B und beliebigen speziellen Kanten,
   samt dem Rest der Woerter in B_0 und B_1 bei regulaeren Knoten und dem Beitrag der Knoten von A_0, die nicht sauber sind, und dem Rest der Woerter mit dem ersten Knoten von B_1 und dem letzten von B_0
5. die Ungleichung fuer Paare von Zellen (2 zeta_s zeta_r) fuer bis zu sechs Knoten von Z und daraus die Schranke fuer zwei Zeilen
6. das Lemma ueber einen Knoten mit einer Zelle (oder je einer an beiden Ecken) und einen typischen Knoten, fuer alle kleinen Anzahlen falscher Kanten
7. die Schranken fuer das Wort zweier Knoten von A_0 fuer beliebige Klassengroessen von B, auch wenn der erste Knoten falsche Kanten nach B_0 hat
8. das Lemma ueber die Klassengroessen (F, F_0, F_1, F_2) fuer alle |beta_j| <= 40 und 0 < xi < 3 omega_n
9. das Lemma ueber die Groessen fuer i = 3: die Werte D_zz' fuer zwei Knoten von A_1, das Wort mit dem ersten Knoten von B_1, die Zahlen pi(z, z') und die Summe ueber alle Paare"""
import itertools, random

def cross(p1, p2, q1, q2):
    p, q = sorted((p1, p2))
    return (p < q1 < q) != (p < q2 < q)
def T(m): return (m - 1) * (m - 2) // 6
def bino(w): return w * (w - 1) // 2
def phi(f, e1, e2): return 1 + (e1 == e2) - (e1 == f) - (e2 == f)

def delta(I, J, px, py, pg):
    """I, J: Klassen der beiden a- und b-Knoten, px, py: Plaetze, pg[s, t]: Seite der Kante"""
    d = int(pg[0, 0] == pg[1, 1] and cross(px[0], py[0], px[1], py[1])) + int(pg[0, 1] == pg[1, 0] and cross(px[0], py[1], px[1], py[0]))
    if I[0] == I[1] and J[0] == J[1]: d += 1
    if I[0] == I[1]:
        i = I[0]; f, g = (0, 1) if px[0] < px[1] else (1, 0)
        W = [pg[f, t] if J[t] == i else ((2 * i + 1) % 3 if J[t] == (i + 1) % 3 else pg[g, t]) for t in (0, 1)]
        d -= W[0] == W[1]
    if J[0] == J[1]:
        j = J[0]; f, g = (0, 1) if py[0] < py[1] else (1, 0)
        W = [pg[s, g] if I[s] == j else (pg[s, f] if I[s] == (j + 1) % 3 else (2 * j + 2) % 3) for s in (0, 1)]
        d -= W[0] == W[1]
    return d

def teil1():
    n = 0
    for I in itertools.product(range(3), repeat=2):
        for J in itertools.product(range(3), repeat=2):
            px = (20 * I[0], 20 * I[1] + (I[0] == I[1])); py = (20 * J[0] + 10, 20 * J[1] + 10 + (J[0] == J[1]))
            free = [(s, t) for s in (0, 1) for t in (0, 1) if (J[t] - I[s]) % 3 != 1]
            for pages in itertools.product(range(3), repeat=len(free)):
                pg = {(s, t): (I[s] + J[t]) % 3 for s in (0, 1) for t in (0, 1)}
                pg.update(zip(free, pages))
                soll = 0
                if I[0] == I[1] and J[0] == J[1] and (J[0] - I[0]) % 3 != 1:
                    outer = pg[0, 1] if J[0] == I[0] else pg[1, 0]
                    soll = 0 if outer in (pg[0, 0], pg[1, 1]) else (2 if pg[0, 0] == pg[1, 1] else 1)
                    assert soll == phi(outer, pg[0, 0], pg[1, 1])
                assert delta(I, J, px, py, pg) == soll; n += 1
    print("1. Delta(Q) ohne vertauschtes Paar:", n, "Faelle")

def teil2():
    n = 0
    for i2 in range(3):                       # x in A_0 (Platz 10), y in B_0 (Platz 9), x' in A_i2, y' in B_j2
        for j2 in range(3):
            px = (10, (5, 25, 45)[i2]); py = (9, (15, 35, 55)[j2])
            for pxy, u, v in itertools.product(range(3), repeat=3):
                if (j2 and u) or (i2 and v): continue
                pg = {(0, 0): pxy, (1, 1): (i2 + j2) % 3, (0, 1): u if j2 == 0 else j2, (1, 0): v if i2 == 0 else i2}
                d = delta((0, i2), (0, j2), px, py, pg)
                if i2 == 0 and j2 == 0: soll = 1 - (u == 0) - (v == 0)
                elif i2 == 0 or j2 == 0: soll = -int(pg[1, 0] == pg[0, 1])
                else: soll = int(i2 == j2)
                assert d == soll; n += 1
    print("2. Delta(Q) mit einem vertauschten Paar:", n, "Faelle")

class Zeichnung:
    def __init__(self, sA, sB):
        self.sA, self.sB = sA, sB; self.A = []; self.B = []; self.pos = {}; c = 0
        for i in range(3):
            for r in range(sA[i]): self.A.append((i, r)); self.pos["a", i, r] = c; c += 1
            for r in range(sB[i]): self.B.append((i, r)); self.pos["b", i, r] = c; c += 1
        self.m, self.n = len(self.A), len(self.B); self.a, self.b = -(-self.m // 3), -(-self.n // 3)
        self.page = {(x, y): (x[0] + y[0]) % 3 for x in self.A for y in self.B}
    def cr(self, x, y, x2, y2): return cross(self.pos[("a",) + x], self.pos[("b",) + y], self.pos[("a",) + x2], self.pos[("b",) + y2])
    def crossings(self):
        g = self.page; t = 0
        for x, x2 in itertools.combinations(self.A, 2):
            for y, y2 in itertools.combinations(self.B, 2):
                t += (g[x, y] == g[x2, y2] and self.cr(x, y, x2, y2)) + (g[x, y2] == g[x2, y] and self.cr(x, y2, x2, y))
        return t
    def zahl(self, typ, z, i, side, pg):
        """Zahl der Kanten von z (in A_i oder B_{i+1}) zur linken oder rechten Nachbarklasse auf der Seite pg"""
        if typ == "a": return sum(self.page[z, y] == pg % 3 for y in self.B if y[0] == ((i + 2) % 3 if side == "l" else i))
        return sum(self.page[x, z] == pg % 3 for x in self.A if x[0] == ((i + 1) % 3 if side == "l" else (i + 2) % 3))
    def vier(self, typ, z, i):
        return (self.zahl(typ, z, i, "l", 2 * i + 1), self.zahl(typ, z, i, "l", 2 * i), self.zahl(typ, z, i, "r", 2 * i + 1), self.zahl(typ, z, i, "r", 2 * i + 2))
    def D(self, typ, k):
        """Summe der D_zz' fuer die Paare der Klasse A_k oder B_k: aus dem Wort und aus den Zahlen lambda, rho"""
        t = 0
        size, unten = (self.sA, self.b) if typ == "a" else (self.sB, self.a)
        for r in range(size[k]):
            for r2 in range(r + 1, size[k]):
                z, z2 = (k, r), (k, r2); w = [unten] * 3
                for u in (self.B if typ == "a" else self.A):
                    if typ == "a": q = self.page[z, u] if u[0] == k else ((2 * k + 1) % 3 if u[0] == (k + 1) % 3 else self.page[z2, u])
                    else: q = self.page[u, z2] if u[0] == k else (self.page[u, z] if u[0] == (k + 1) % 3 else (2 * k + 2) % 3)
                    w[q] -= 1
                i = k if typ == "a" else (k + 2) % 3
                if typ == "a": gegen, rechts, links = (self.b - self.sB[(i + 1) % 3], self.b - self.sB[i], self.b - self.sB[(i + 2) % 3])
                else: gegen, rechts, links = (self.a - self.sA[i], self.a - self.sA[(i + 2) % 3], self.a - self.sA[(i + 1) % 3])
                rho, rho2 = self.vier(typ, z, i)[2:]; lam, lam2 = self.vier(typ, z2, i)[:2]
                assert [w[(2 * i + 1) % 3], w[2 * i % 3], w[(2 * i + 2) % 3]] == [gegen - rho - lam, rechts + rho + rho2 - lam2, links + lam + lam2 - rho2]
                t += sum(map(bino, w))
        return t
    def Dpaar(self, z, z2):
        """D_zz' fuer z vor z' in B_k, aus dem Wort"""
        k = z[0]; w = [self.a] * 3
        for u in self.A: w[self.page[u, z2] if u[0] == k else (self.page[u, z] if u[0] == (k + 1) % 3 else (2 * k + 2) % 3)] -= 1
        return sum(map(bino, w))
    def phis(self):
        t = 0; g = self.page
        for i in range(3):
            for x, x2 in itertools.combinations([v for v in self.A if v[0] == i], 2):
                for y, y2 in itertools.combinations([v for v in self.B if v[0] == i], 2): t += phi(g[x, y2], g[x, y], g[x2, y2])
                for y, y2 in itertools.combinations([v for v in self.B if v[0] == (i + 2) % 3], 2): t += phi(g[x2, y], g[x, y], g[x2, y2])
        return t
    def V(self, x, y):
        i = x[0]; sA, sB = self.sA, self.sB; h, r = x[1], sA[i] - 1 - x[1]; h2, r2 = y[1], sB[y[0]] - 1 - y[1]
        vor = [self.vier("a", (i, k), i) for k in range(h)] + [self.vier("b", (y[0], k), i) for k in range(h2)]
        nach = [self.vier("a", (i, k), i) for k in range(x[1] + 1, sA[i])] + [self.vier("b", (y[0], k), i) for k in range(y[1] + 1, sB[y[0]])]
        i1, i2 = (i + 1) % 3, (i + 2) % 3
        if self.page[x, y] == 2 * i % 3:
            return sA[i1] * sB[i2] - h * h2 - r * r2 + sB[i] * h + sA[i2] * h2 - sum(2 * z[2] + z[3] for z in vor) - sum(z[0] - z[1] for z in nach)
        return sA[i2] * sB[i] - h * h2 - r * r2 + sB[i2] * r + sA[i1] * r2 - sum(2 * z[0] + z[1] for z in nach) - sum(z[2] - z[3] for z in vor)

def teil3(N):
    for s in range(N):
        rnd = random.Random(s); Z = Zeichnung([rnd.randint(1, 4) for _ in range(3)], [rnd.randint(1, 4) for _ in range(3)])
        p1, p2 = (0, 0.2, 0.6)[s % 3], (0, 0.1, 0.4, 0.8)[s % 4]
        for x in Z.A:
            for y in Z.B:
                if rnd.random() < (p2 if (y[0] - x[0]) % 3 == 1 else p1): Z.page[x, y] = (x[0] + y[0] + rnd.randint(1, 2)) % 3
        P = [(x, y) for x in Z.A for y in Z.B if (y[0] - x[0]) % 3 == 1 and Z.page[x, y] != (x[0] + y[0]) % 3]
        eps = 0
        for e, f in itertools.combinations(P, 2):
            if e[0] != f[0] and e[1] != f[1] and Z.cr(*e, *f):
                ne, nf = (e[0][0] + e[1][0]) % 3, (f[0][0] + f[1][0]) % 3; pe, pf = Z.page[e], Z.page[f]
                t = (pe == pf) + (ne == nf) - (pe == nf) - (ne == pf)
                assert t >= -2 and (t == 1 or pe != pf or ne == nf); eps += t
        al = sum((Z.a - s) * (Z.a - s - 1) for s in Z.sA); be = sum((Z.b - s) * (Z.b - s - 1) for s in Z.sB)
        assert al * be % 4 == 0
        assert Z.crossings() == T(Z.m) * T(Z.n) + sum(Z.D(typ, k) for typ in "ab" for k in range(3)) + Z.phis() + sum(Z.V(x, y) for x, y in P) + eps - al * be // 4
    print("3. genaue Formel fuer c:", N, "zufaellige Zeichnungen")

def teil4(N):
    gleich = reg = unsauber = rest2 = 0
    for s in range(N):
        rnd = random.Random(s); a = rnd.randint(3, 5); sB = [rnd.randint(1, 6) for _ in range(3)]
        Z = Zeichnung([a, a - 2, a], sB); b = Z.b; be = [b - t for t in sB]; p = (0, 0.05, 0.2, 0.6)[s % 4]
        if s % 8 >= 4:                                                         # wie in den Zeichnungen: der Knoten neben B_0 bzw. B_1 hat falsche Kanten
            for u in range(sB[0]): Z.page[(0, a - 1), (0, u)] = 1
            for u in range(sB[1]): Z.page[(2, 0), (1, u)] = 2
        for x in Z.A:
            for y in Z.B:
                if (y[0] - x[0]) % 3 != 1 and rnd.random() < p: Z.page[x, y] = rnd.randrange(3)
        S = [u for u in range(sB[1]) if rnd.random() < 0.5]; S2 = [u for u in range(sB[0]) if rnd.random() < 0.5]; k, l = len(S), len(S2)
        for u in S: Z.page[(0, 0), (1, u)] = 0
        for u in S2: Z.page[(2, a - 1), (0, u)] = 0
        falsch = lambda x, y: Z.page[x, y] != (x[0] + y[0]) % 3
        R1 = [u for u in range(sB[1]) if u not in S and not any(falsch((1, r), (1, u)) for r in range(a - 2)) and Z.page[(2, 0), (1, u)] == 2 and not any(falsch((2, r), (1, u)) for r in range(1, a))]
        R0 = [u for u in range(sB[0]) if u not in S2 and not any(falsch((1, r), (0, u)) for r in range(a - 2)) and Z.page[(0, a - 1), (0, u)] == 1 and not any(falsch((0, r), (0, u)) for r in range(a - 1))]
        D0 = lambda u, w: Z.Dpaar((0, u), (0, w)); D1 = lambda u, w: Z.Dpaar((1, u), (1, w)); reg += len(R0) + len(R1)
        rest = sum(D1(u, w) for w in R1 for u in range(w)) + sum(D0(u, w) for u in R0 for w in range(u + 1, sB[0]))
        T2 = Z.D("a", 0) + Z.D("a", 1) + Z.D("a", 2) + Z.D("b", 2) + Z.phis() + rest
        La = sum(Z.vier("a", (0, r), 0)[0] - Z.vier("a", (0, r), 0)[1] for r in range(1, a))
        Lb = sum(Z.vier("a", (2, r), 2)[2] - Z.vier("a", (2, r), 2)[3] for r in range(a - 1))
        d = Z.crossings() - (T(Z.m) * T(Z.n) - (k + l) * (b + (a - 2) * be[2]) + (a - 1) * (k * be[1] + l * be[0] + k * k + l * l) + k * l + T2 - k * La - l * Lb - sum(map(bino, be)))
        assert d >= 0; gleich += d == 0
        # Hat der erste Knoten von B_1 nur die falsche Kante zum ersten Knoten von A_2, auf Seite 2, dann bleibt mehr uebrig; ebenso beim letzten Knoten von B_0
        g = Z.page; mehr = 0
        if g[(2, 0), (1, 0)] == 2 and not any(falsch((2, r), (1, 0)) for r in range(1, a)):
            for u in range(1, sB[1]): c1, c0 = (sum(g[(1, r), (1, u)] == q for r in range(a - 2)) for q in (1, 0)); mehr += c1 * c1 + c1 * c0 + c0 * c0
        if g[(0, a - 1), (0, sB[0] - 1)] == 1 and not any(falsch((0, r), (0, sB[0] - 1)) for r in range(a - 1)):
            for u in range(sB[0] - 1): c1, c0 = (sum(g[(1, r), (0, u)] == q for r in range(a - 2)) for q in (2, 0)); mehr += c1 * c1 + c1 * c0 + c0 * c0
        assert d >= mehr; rest2 += mehr > 0
        # Knoten x_r mit r < a und einer falschen Kante nach B_0: jeder traegt mindestens (Zahl der regulaeren Knoten von B_0) - 1 bei
        wahl = {r: rnd.choice([u for u in range(sB[0]) if falsch((0, r), (0, u))]) for r in range(a - 1) if any(falsch((0, r), (0, u)) for u in range(sB[0]))}
        g = Z.page; summe = 0
        for r, u in wahl.items():
            for w in R0:
                if w != u:
                    y, y2 = (0, min(u, w)), (0, max(u, w)); summe += phi(g[(0, r), y2], g[(0, r), y], g[(0, a - 1), y2])
        summe += sum(D0(w, u) for u in set(wahl.values()) for w in R0 if w < u)
        assert summe >= len(wahl) * (len(R0) - 1); unsauber += len(wahl) if len(R0) > 1 else 0
    print("4. Schranke durch die speziellen Kanten:", N, "zufaellige Zeichnungen,", gleich, "mal Gleichheit,", reg, "regulaere und", unsauber, "nicht saubere Knoten,", rest2, "mal mit weiterem Rest")

def psi(b0, b1, b2):
    if max(b0, b1) <= b2: return bino(b0) + bino(b1) + bino(b2)
    return bino(min(b0, b1)) if min(b0, b1) <= b2 else 0

def teil5(N):
    """S, R: Seiten der Kanten von x_s und x_r zu den Knoten von Z; F = Phi_sr, E = E_sr"""
    n = m = 0; best = {}; scharf = False
    for t in range(1, N + 1):
        for S in itertools.product(range(3), repeat=t):
            for R in itertools.product(range(3), repeat=t):
                F = E = 0; n += 1
                for u in range(t):
                    E += (2 if S[u] == 1 == R[u] else ({S[u], R[u]} == {0, 1})) * (t - 1 - u)
                    for v in range(u + 1, t): F += phi(R[u], S[u], R[v])
                key = S.count(1), R.count(1), R.count(0); best[key] = min(best.get(key, 10 ** 9), F + E)
    for (zs, zr, zr2), w in best.items():
        d = w + zr * zr + zr + zr * zr2 - 2 * zs * zr; assert d >= 0; scharf |= d == 0 < zs * zr
        for be in itertools.product(range(-5, 6), repeat=3):
            th, ta = max(be[1] - be[2], 0), max(be[2] - be[1], 0); soll = psi(*be) + (zr * (2 * zs + ta - 1) if ta else max(zs - th, 0) * max(zr - th, 0))
            for la, la2 in itertools.product(range(zr, zr + 3), range(zr2, zr2 + 3)):
                assert bino(be[1] - la) + bino(be[0] - la2) + bino(be[2] + la + la2) + w >= soll; m += 1
    print("5. Paare von Zellen:", n, "Faelle, scharf:", scharf, "- zwei Zeilen:", m, "Faelle")

def teil6(N):
    """x_r y ist auf Seite 1, x_r y0 auf Seite 2, y0 hat falsche Kanten hoechstens zu x_1 und x'_1"""
    n = aus = 0
    D = lambda rho, rho2, lam, lam2: bino(2 - rho - lam) + bino(rho + rho2 - lam2) + bino(lam + lam2 - rho2)
    for p1, p0 in itertools.product(range(3), repeat=2):                      # Seiten von x_1 y und x_1 y0
        for l0, l02 in ((0, 0), (1, 0), (0, 1)):                              # lambda und lambda' von y0
            for lam, lam2, e1, e2 in itertools.product(range(N), repeat=4):   # y: lambda, lambda', weitere Kanten nach A_0
                rho, rho2 = (p1 == 0) + e1, (p1 == 1) + 1 + e2; n += 2
                assert phi(1, p1, 2) + D(rho, rho2, l0, l02) >= 1             # y vor y0
                if phi(2, p0, 1) + D(p0 == 0, p0 == 1, lam, lam2) == 0:       # y0 vor y
                    assert p0 == 2 and lam == 1 and lam2 == 0; aus += 1
    m = 0; klein = 99
    for p1, p0, q1, q0 in itertools.product(range(3), repeat=4):              # Seiten von x_1 y, x_1 y0, x'_1 y, x'_1 y0; Zellen x_r y (Seite 1) und x'_s y (Seite 2)
        for e in itertools.product(range(N), repeat=4):
            rho, rho2, lam, lam2 = (p1 == 0) + e[0], (p1 == 1) + 1 + e[1], (q1 == 0) + e[2], (q1 == 2) + 1 + e[3]
            r0, r02, l0, l02 = p0 == 0, p0 == 1, q0 == 0, q0 == 2; m += 2
            klein = min(klein, phi(1, p1, 2) + phi(1, 2, q0) + D(rho, rho2, l0, l02), phi(2, p0, 1) + phi(2, 1, q1) + D(r0, r02, lam, lam2))
    assert klein >= 2
    print("6. Knoten mit Zelle und typischer Knoten:", n, "Faelle,", aus, "Ausnahmen, alle wie im Lemma - Zellen an beiden Ecken:", m, "Faelle, mindestens", klein)

def teil7(N, B):
    n = 0
    for be in itertools.product(range(-B, B + 1), repeat=3):
        p = psi(*be)
        for la, la2 in itertools.product(range(N), repeat=2):
            D = bino(be[1] - la) + bino(be[0] - la2) + bino(be[2] + la + la2); n += 1
            assert D == sum(map(bino, be)) + la * (la + be[2] - be[1]) + la2 * (la2 + be[2] - be[0]) + la * la2
            assert D >= p and D >= p + la * (la + la2 + be[2] - be[1])
    # Hat der erste Knoten auch falsche Kanten nach B_0 (rho auf Seite 1), so ist schon der erste der drei Summanden gross genug, und die beiden anderen sind nie negativ
    assert all(bino(w) >= 0 for w in range(-2 * N - B, 2 * N + B + 1)) and all(bino(-x - rho) >= bino(x + 1) for x in range(N + B) for rho in range(N))
    print("7. Woerter in A_0:", n, "Faelle")

def teil8(B):
    """F = xi s / 2 + mu xi^2 - Psi fuer alle Groessen, verglichen mit den Zeilen 0, 1 und 2 der Tabelle; in Zeile 3 steht fuer xi >= 1 die Zahl t* statt Psi"""
    from fractions import Fraction as Q
    n = 0; eng = {}
    zeilen = {0: ((0, 0, 0), (-1, 0, 1), (-1, -1, 2), (-2, -1, 3)), 2: ((0, 1, 1), (0, 0, 2), (-1, 0, 3), (-1, -1, 4)), 1: ((0, 0, 1), (-1, 0, 2), (-1, -1, 3), (-2, -1, 4))}
    Fi = {0: ((0, Q(1, 8), 0), (Q(3, 2), Q(1, 16), 1), (3, Q(1, 16), 3)), 2: ((Q(1, 2), Q(1, 8), 0), (2, Q(1, 16), 1), (Q(7, 2), Q(1, 16), 4)), 1: ((1, Q(1, 16), 0), (Q(5, 2), Q(1, 16), 2), (4, Q(1, 16), 5))}
    ende = {0: Q(26, 9), 2: Q(17, 6), 1: Q(40, 11)}; stern = {0: Q(22, 3), 2: Q(33, 4), 1: Q(115, 11)}
    def werte(b0, b1, b2):
        t0, t1 = max(b2 - b0, 0), max(b2 - b1, 0)
        return Q(t0 + t1, 2), Q(1, 16 if t0 and t1 else 8), psi(b0, b1, b2) + Q(bino(min(b2, 0)), 2)
    for d in range(3):
        for z, f in zip(zeilen[d], Fi[d]): assert werte(*z) == f
        punkte = [Q(g, 8) for g in range(1, 32) if Q(g, 8) < ende[d]] + [Q(1, 16), Q(3, 16), ende[d] - Q(1, 10 ** 6)]
        for b0 in range(-B, B + 1):
            for b1 in range(b0, B + 1):
                b2 = d - b0 - b1
                if (b0, b1, b2) in zeilen[d][:3]: continue
                u, mu, Ps = werte(b0, b1, b2); s = 2 * u; n += 1; drei = (b0, b1, b2) == zeilen[d][3]
                if drei: assert Ps == {0: 7, 2: 8, 1: 10}[d] and stern[d] - Ps == {0: Q(1, 3), 2: Q(1, 4), 1: Q(5, 11)}[d]
                if b1 <= b2: assert Ps == Q(s * s, 12) + Q((b0 - b1) ** 2, 4) - (Q(1, 3) if d else 0) and s == 3 * b2 - d
                for xi in punkte:
                    f = [x * xi + y * xi * xi - c for x, y, c in Fi[d]]
                    if drei and xi >= 1:
                        assert u * xi + mu * xi * xi - stern[d] == f[2] + Q(3, 2) * (xi - ende[d]) < f[2]; continue
                    ab = max(f) - (u * xi + mu * xi * xi - Ps)
                    assert ab >= min(xi / 2 + Ps, Q(1, 11)) and ab * 1000 >= xi + xi * s + Ps
                    if ab < Q(1, 10): eng.setdefault((b0, b1, b2), []).append(xi)
        for xi in punkte:
            if xi > Q(3, 2): assert Fi[d][1][0] * xi + Fi[d][1][1] * xi ** 2 - Fi[d][1][2] - (Fi[d][0][0] * xi + Fi[d][0][1] * xi ** 2) > Q(1, 5)
    print("8. Klassengroessen:", n, "Faelle, Abstand kleiner als 1/10 nur fuer", {k: "xi >= " + str(float(min(v))) for k, v in eng.items() if min(v) > 1}, "und fuer xi <= 3/16")
    assert all(min(v) > 1 or max(v) <= Q(3, 16) for v in eng.values())

def teil9(N, M):
    from fractions import Fraction as Q
    n = 0
    for lam, lam2 in itertools.product(range(4 * N), repeat=2):               # Wort des ersten Knotens von B_1 (rho = 0, rho' = 1) und eines weiteren
        assert bino(-lam) + bino(1 - lam2) + bino(1 + lam + lam2) == lam ** 2 + lam * lam2 + lam2 ** 2 + lam
    for be in ((-1, -2, 3), (-1, -1, 4), (-1, -2, 4)):                         # beta_0, beta_1, beta_2
        for rho, rho2, lam, lam2 in itertools.product(range(N), repeat=4):
            D = bino(be[2] - rho - lam) + bino(be[1] + rho + rho2 - lam2) + bino(be[0] + lam + lam2 - rho2); n += 1
            R, R2, W = rho >= 2, lam >= 2, rho < 2 <= rho + rho2
            if sum(be) == 0: soll = int(not (R or (W and R2)))
            elif sum(be) == 2: soll = int(not (R or R2))
            else: soll = 0 if R else 2 if not R2 else 0 if W else 1
            assert D >= soll
    m = 0; klein = {}
    for t in range(1, M + 1):                                                  # Seiten der Kanten von z und z' zu y_2, ..., y_(t+1); 2 ist die richtige Seite
        for S in itertools.product(range(3), repeat=t):
            for R in itertools.product(range(3), repeat=t):
                w = sum(2 if S[u] == R[u] else 1 for u in range(t) if 2 not in (S[u], R[u])) + sum(phi(S[v], S[u], R[v]) for u in range(t) for v in range(u + 1, t)); m += 1
                if min(t - S.count(2), t - R.count(2)) >= 1: klein[1] = min(klein.get(1, 9), w)
                if min(S.count(0), R.count(0)) >= 1: klein[2] = min(klein.get(2, 9), w)
    assert klein == {1: 1, 2: 2}
    for g in range(1, 45):                                                     # die Summen ohne O(a), fuer alle Anzahlen u, v, w
        for u in range(g + 1):
            for v in range(g + 1):
                e = max(g - u - v, 0)
                for w in range(g - u + 1):
                    q = u * u + u * w + Q(w * w, 2) + v * v
                    assert Q((g - u) ** 2, 2) - v * w + q >= Q(g * g, 3) and Q(e * e, 2) + q >= Q(g * g, 4) and Q((g - u) ** 2 + e * e, 2) - v * w + q >= Q(5 * g * g, 11)
    print("9. Groessen fuer i = 3:", n, "Woerter,", m, "Faelle fuer zwei Knoten von A_1, Summen fuer bis zu 44 Knoten")

if __name__ == "__main__":
    teil1(); teil2(); teil3(3000); teil4(4000); teil5(6); teil6(6); teil7(12, 8); teil8(40); teil9(12, 5)
    print("alles in Ordnung")
