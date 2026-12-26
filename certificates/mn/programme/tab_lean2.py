"""Schreibt TabA, TabB, TabC, TabD, TabE und Tables.lean aus Data.lean; die Tabellen fuer die Wurzeln `a b b` in kleineren Teilen (weniger Speicher). Aufruf: ordner Flag"""
import re,sys
d=sys.argv[1]; s=open(d+"/Data.lean").read(); kopf="namespace BookCrossing.Flag\nset_option Elab.async false\n"
name=lambda p:sorted(set(re.findall(rf"^def ({p}_\d+) ",s,re.M)),key=lambda x:int(x.split('_')[1]))
A,B,C=name("da"),name("db"),name("dc")
lit="import BookCrossing.Flag.Lit\nimport BookCrossing.Flag.Data\n"
def schreibe(f,t): open(f"{d}/{f}.lean","w").write(t); print(f,len(t))
g=lambda x:"g"+x[1:]
schreibe("TabA",lit+"/-! Products of the rows of the tables for the roots `a a a b b`. -/\n"+kopf+"".join(f"literal {g(x)} := gt3 {x} by val3 {x}\n" for x in A)+"end BookCrossing.Flag\n")
schreibe("TabB",lit+"/-! Products of the rows of the tables for the roots `a a b a b`. -/\n"+kopf+"".join(f"literal {g(x)} := gt3 {x} by val3 {x}\n" for x in B)+"end BookCrossing.Flag\n")
schreibe("TabC",lit+"/-! Products of the rows of the tables for the roots `a b b b b`. -/\n"+kopf+"".join(f"literal {g(x)} := gt4 {x} by val4 {x}\n" for x in C)+"end BookCrossing.Flag\n")
paare=[(0,5),(1,4),(2,3),(6,11),(7,10),(8,9)]; gruppen=[(0,5,1,4),(2,3,6,11),(7,10,8,9)]; zeig=lambda L:"["+", ".join(map(str,L))+"]"
for X,f,T,txt in (("A","TabD","dd_0","on one page, both directions and both choices of the names together"),("B","TabE","dd_1","on two pages, both directions together")):
    schreibe(f,lit+f"/-! Products of the rows of the table for the roots `a b b` {txt}. The gaps are divided into parts to save memory. -/\n"+kopf+"".join(f"literal gs{X}_{p[0]}_{k} := tabR (sym{X} {T}) {zeig(p)} {zeig(q)} by val{X} {T} {p[0]} {zeig(q)}\n" for p in paare for k,q in enumerate(gruppen))+"end BookCrossing.Flag\n")
def def_(n): return re.search(rf"^def {n} : .*? := (\[.*?\])\n(?=\n|def |end )",s,re.M|re.S).group(1)
umb=lambda t:re.sub(r"\bd([abc]_\d+)",r"g\1",t)
o=["import BookCrossing.Flag.TabA","import BookCrossing.Flag.TabB","import BookCrossing.Flag.TabC","import BookCrossing.Flag.TabD","import BookCrossing.Flag.TabE","/-! The tables of products. -/","namespace BookCrossing.Flag"]
for n,typ in (("tab1a","List (List (List (List Nat)))"),("tab1b","List (List (List (List Nat)))"),("tab2","List (List (List Nat))")): o.append(f"noncomputable def g{n} : {typ} := {umb(def_(n))}")
def eintrag(X,a,b):
    (p,r),=[(p,p.index(a)) for p in paare if a in p]; (k,t),=[(k,q.index(b)) for k,q in enumerate(gruppen) if b in q]; return p[0],k,r,t
def matrix(f): return "[\n  "+",\n  ".join("["+", ".join(f(a,b) for b in range(12))+"]" for a in range(12))+"]"
def nam(X): return lambda a,b: (lambda e: f"ix 0 (ix [] gs{X}_{e[0]}_{e[1]} {e[2]}) {e[3]}")(eintrag(X,a,b))
o.append("noncomputable def gsA : List (List Nat) := "+matrix(nam("A"))); o.append("noncomputable def gsB : List (List Nat) := "+matrix(nam("B")))
o.append("theorem gt3_nil : gt3 [] = [] := rfl\ntheorem gt4_nil : gt4 [] = [] := rfl")
o.append("theorem gtab1a_eq : gtab1a = tab1a.map fun l => l.map gt3 := by\n  simp only [gtab1a, tab1a, List.map_cons, List.map_nil, gt3_nil, "+", ".join(g(x)+".eq" for x in A)+"]")
o.append("theorem gtab1b_eq : gtab1b = tab1b.map fun l => l.map gt3 := by\n  simp only [gtab1b, tab1b, List.map_cons, List.map_nil, gt3_nil, "+", ".join(g(x)+".eq" for x in B)+"]")
o.append("theorem gtab2_eq : gtab2 = tab2.map gt4 := by\n  simp only [gtab2, tab2, List.map_cons, List.map_nil, gt4_nil, "+", ".join(g(x)+".eq" for x in C)+"]")
def allg(a,b):
    p,k,r,t=eintrag("A",a,b); return f"ix 0 (ix [] (tabR F {zeig([q for q in paare if q[0]==p][0])} {zeig(gruppen[k])}) {r}) {t}"
o.append("/-- the table from its parts -/\ntheorem tab_parts (F : Nat → Nat → Nat) : "+matrix(allg)+" = tab F gap_12 := rfl")
for X,T in (("A","dd_0"),("B","dd_1")): o.append(f"theorem gs{X}_eq : gs{X} = tab (sym{X} {T}) gap_12 := by\n  simp only [gs{X}, "+", ".join(f"← gs{X}_{p[0]}_{k}.eq" for p in paare for k in range(3))+f"]\n  exact tab_parts (sym{X} {T})")
o.append("end BookCrossing.Flag"); schreibe("Tables","\n".join(o)+"\n")
