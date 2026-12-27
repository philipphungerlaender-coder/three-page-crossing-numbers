"""Lean files of the certificate: Data.lean (the integer functions), TabA.lean to TabE.lean and Tables.lean (the products of their rows, packed into large numbers).

    python3 write_lean.py certificate.pkl DIRECTORY
"""
import re, sys, pickle, numpy as np
NAMES = {(3, 2): 'd', (1, 4): 'dc_', (1, 2): 'dd_'}

def position(t, places, code):
    """row (place of the further vertices) and digits of a flag in the tables of the Lean files"""
    if t[:2] != (1, 2): return places[0][0] - 1, code
    (g1, first), (g2, _) = places; d = [(code//3**(3 - i)) % 3 for i in range(4)]
    if first == 0: a0, a1, b, c = d; g, h = g1 - 1, g2 - 1
    else: b, a0, a1, c = d; g, h = g2 - 1, g1 - 1
    return (2*g + first if g == h else 6 + 2*g + (0 if h == (g + 1) % 3 else 1)), 27*a0 + 9*a1 + 3*b + c

def data(cert, blocks):
    A, KS = cert['A'], cert['KS']; assert A % 18 == 0; T = {}
    for b, rows in zip(blocks, cert['rows']):
        k = b['t'][:2]; ng, nd = {(3, 2): (5, 27), (1, 4): (5, 81), (1, 2): (12, 81)}[k]; ix = np.array([g*nd + d for g, d in (position(b['t'], *f) for f in b['flags'])]); X = np.zeros((sum(map(len, rows)), ng*nd), np.int64); X[:, ix] = np.concatenate(rows); assert np.abs(X).max() < 32768
        word, code = b['typ']; T[NAMES[k] + ({(0, 0, 0, 1, 1): 'a_', (0, 0, 1, 0, 1): 'b_'}[word] if k == (3, 2) else '') + str(code)] = X.reshape(-1, ng, nd)
    pack = lambda X: "[" + ", ".join("0x%x" % sum((int(v) + 32768) << (16*k) for k, v in enumerate(z)) for z in X) + "]"
    o = ["/-! Certificate for the general lower bound: integer functions on the flags with roots `a a a b b` (`tab1a`), `a a b a b` (`tab1b`), `a b b b b` (`tab2`) and `a b b` (`tab3`).\nEvery number packs the values `u + 2 ^ 15` (16 bits each) for all choices of the pages at the further vertices; every row contains one number for each position of these vertices. -/",
         "namespace BookCrossing.Flag\nset_option maxRecDepth 16384\n", f"def cA : Nat := {A}", f"def cB : Nat := {A//18 + KS}", f"def cP : Nat := {6*KS}", f"def cQ : Nat := {9*KS}",
         f"/-- factor of the square; `cA`, `cB`, `cP` and `cQ` are chosen such that the terms with `cK` give a square -/\ndef cK : Nat := {KS}\n"]
    for k in ('d[ab]_', 'dc_', 'dd_'):
        for n in sorted((n for n in T if re.match(k, n)), key=lambda n: (n[1], int(n.split('_')[1]))): o.append(f"def {n} : List (List Nat) := [\n  " + ",\n  ".join(map(pack, T[n])) + "]")
    g = lambda n: n if n in T else "[]"
    for w in 'ab': o.append(f"\ndef tab1{w} : List (List (List (List Nat))) := [\n  " + ",\n  ".join("[" + ", ".join(g(f'd{w}_{i*27 + j}') for j in range(27)) + "]" for i in range(9)) + "]")
    o.append("\ndef tab2 : List (List (List Nat)) := [" + ", ".join(g(f'dc_{p}') for p in range(27)) + "]"); o.append("def tab3 : List (List (List Nat)) := [" + ", ".join(g(f'dd_{p}') for p in range(2)) + "]\nend BookCrossing.Flag"); return "\n".join(o) + "\n"

PAIRS = [(0, 5), (1, 4), (2, 3), (6, 11), (7, 10), (8, 9)]; PARTS = [(0, 5, 1, 4), (2, 3, 6, 11), (7, 10, 8, 9)]       # the table for the roots `a b b` is computed in parts
def tables(s, write):
    """the other files from the text of Data.lean"""
    names = lambda p: sorted(set(re.findall(rf"^def ({p}_\d+) ", s, re.M)), key=lambda x: int(x.split('_')[1])); A, B, C = names("da"), names("db"), names("dc"); g = lambda x: "g" + x[1:]; show = lambda L: "[" + ", ".join(map(str, L)) + "]"
    head = "namespace BookCrossing.Flag\nset_option Elab.async false\n"; top = "import BookCrossing.Flag.Lit\nimport BookCrossing.Flag.Data\n"
    for f, L, k, roots in (("TabA", A, 3, "a a a b b"), ("TabB", B, 3, "a a b a b"), ("TabC", C, 4, "a b b b b")):
        write(f, top + f"/-! Products of the rows of the tables for the roots `{roots}`. -/\n" + head + "".join(f"literal {g(x)} := gt{k} {x} by val{k} {x}\n" for x in L) + "end BookCrossing.Flag\n")
    for X, f, T, text in (("A", "TabD", "dd_0", "on one page, both directions and both choices of the names together"), ("B", "TabE", "dd_1", "on two pages, both directions together")):
        write(f, top + f"/-! Products of the rows of the table for the roots `a b b` {text}. The gaps are divided into parts to save memory. -/\n" + head + "".join(f"literal gs{X}_{p[0]}_{k} := tabR (sym{X} {T}) {show(p)} {show(q)} by val{X} {T} {p[0]} {show(q)}\n" for p in PAIRS for k, q in enumerate(PARTS)) + "end BookCrossing.Flag\n")
    body = lambda n: re.sub(r"\bd([abc]_\d+)", r"g\1", re.search(rf"^def {n} : .*? := (\[.*?\])\n(?=\n|def |end )", s, re.M | re.S).group(1))
    o = ["import BookCrossing.Flag.TabA", "import BookCrossing.Flag.TabB", "import BookCrossing.Flag.TabC", "import BookCrossing.Flag.TabD", "import BookCrossing.Flag.TabE", "/-! The tables of products. -/", "namespace BookCrossing.Flag"]
    for n, typ in (("tab1a", "List (List (List (List Nat)))"), ("tab1b", "List (List (List (List Nat)))"), ("tab2", "List (List (List Nat))")): o.append(f"noncomputable def g{n} : {typ} := {body(n)}")
    def entry(a, b): (p, r), = [(p, p.index(a)) for p in PAIRS if a in p]; (k, t), = [(k, q.index(b)) for k, q in enumerate(PARTS) if b in q]; return p, k, r, t
    matrix = lambda f: "[\n  " + ",\n  ".join("[" + ", ".join(f(*entry(a, b)) for b in range(12)) + "]" for a in range(12)) + "]"
    for X in "AB": o.append(f"noncomputable def gs{X} : List (List Nat) := " + matrix(lambda p, k, r, t: f"ix 0 (ix [] gs{X}_{p[0]}_{k} {r}) {t}"))
    o.append("theorem gt3_nil : gt3 [] = [] := rfl\ntheorem gt4_nil : gt4 [] = [] := rfl"); eqs = lambda L: ", ".join(g(x) + ".eq" for x in L)
    for n, L in (("1a", A), ("1b", B)): o.append(f"theorem gtab{n}_eq : gtab{n} = tab{n}.map fun l => l.map gt3 := by\n  simp only [gtab{n}, tab{n}, List.map_cons, List.map_nil, gt3_nil, {eqs(L)}]")
    o.append(f"theorem gtab2_eq : gtab2 = tab2.map gt4 := by\n  simp only [gtab2, tab2, List.map_cons, List.map_nil, gt4_nil, {eqs(C)}]")
    o.append("/-- the table from its parts -/\ntheorem tab_parts (F : Nat → Nat → Nat) : " + matrix(lambda p, k, r, t: f"ix 0 (ix [] (tabR F {show(p)} {show(PARTS[k])}) {r}) {t}") + " = tab F gap_12 := rfl")
    for X, T in (("A", "dd_0"), ("B", "dd_1")): o.append(f"theorem gs{X}_eq : gs{X} = tab (sym{X} {T}) gap_12 := by\n  simp only [gs{X}, " + ", ".join(f"← gs{X}_{p[0]}_{k}.eq" for p in PAIRS for k in range(3)) + f"]\n  exact tab_parts (sym{X} {T})")
    write("Tables", "\n".join(o + ["end BookCrossing.Flag"]) + "\n")

if __name__ == "__main__":
    def write(name, text): open(f"{sys.argv[2]}/{name}.lean", "w").write(text); print(name, len(text))
    text = data(pickle.load(open(sys.argv[1], 'rb')), pickle.load(open('blocks.pkl', 'rb'))['blocks']); write("Data", text); tables(text, write)
