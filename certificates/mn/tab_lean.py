"""Schreibt die Dateien mit den Produkttabellen (TabA, TabB, TabC, TabD, TabE) und Tables.lean aus Data.lean. Aufruf: ordner Flag"""
import re,sys
d=sys.argv[1]; s=open(d+"/Data.lean").read(); kopf="namespace BookCrossing.Flag\nset_option Elab.async false\n"
name=lambda p:sorted(set(re.findall(rf"^def ({p}_\d+) ",s,re.M)),key=lambda x:int(x.split('_')[1]))
A,B,C=name("da"),name("db"),name("dc")
lit="import BookCrossing.Flag.Lit\nimport BookCrossing.Flag.Data\n"
def schreibe(f,t): open(f"{d}/{f}.lean","w").write(t); print(f,len(t))
g=lambda x:"g"+x[1:]   # da_0 -> ga_0
schreibe("TabA",lit+"/-! Products of the rows of the tables for the roots `a a a b b`. -/\n"+kopf+"".join(f"literal {g(x)} := gt3 {x} by val3 {x}\n" for x in A)+"end BookCrossing.Flag\n")
schreibe("TabB",lit+"/-! Products of the rows of the tables for the roots `a a b a b`. -/\n"+kopf+"".join(f"literal {g(x)} := gt3 {x} by val3 {x}\n" for x in B)+"end BookCrossing.Flag\n")
schreibe("TabC",lit+"/-! Products of the rows of the tables for the roots `a b b b b`. -/\n"+kopf+"".join(f"literal {g(x)} := gt4 {x} by val4 {x}\n" for x in C)+"end BookCrossing.Flag\n")
teile=[(0,5),(1,4),(2,3),(6,11),(7,10),(8,9)]
schreibe("TabD",lit+"/-! Products of the rows of the table for the roots `a b b` on one page, both directions and both choices of the names together. -/\n"+kopf+"".join(f"literal gsA_{a} := tabR (symA dd_0) [{a}, {b}] gap_12 by valA dd_0 {a}\n" for a,b in teile)+"end BookCrossing.Flag\n")
schreibe("TabE",lit+"/-! Products of the rows of the table for the roots `a b b` on two pages, both directions together. -/\n"+kopf+"".join(f"literal gsB_{a} := tabR (symB dd_1) [{a}, {b}] gap_12 by valB dd_1 {a}\n" for a,b in teile)+"end BookCrossing.Flag\n")
def def_(n): return re.search(rf"^def {n} : .*? := (\[.*?\])\n(?=\n|def |end )",s,re.M|re.S).group(1)
umb=lambda t:re.sub(r"\bd([abc]_\d+)",r"g\1",t)
o=["import BookCrossing.Flag.TabA","import BookCrossing.Flag.TabB","import BookCrossing.Flag.TabC","import BookCrossing.Flag.TabD","import BookCrossing.Flag.TabE","/-! The tables of products. -/","namespace BookCrossing.Flag"]
for n,typ in (("tab1a","List (List (List (List Nat)))"),("tab1b","List (List (List (List Nat)))"),("tab2","List (List (List Nat))")): o.append(f"noncomputable def g{n} : {typ} := {umb(def_(n))}")
o.append("noncomputable def gsA : List (List Nat) := [ix [] gsA_0 0, ix [] gsA_1 0, ix [] gsA_2 0, ix [] gsA_2 1, ix [] gsA_1 1, ix [] gsA_0 1, ix [] gsA_6 0, ix [] gsA_7 0, ix [] gsA_8 0, ix [] gsA_8 1, ix [] gsA_7 1, ix [] gsA_6 1]")
o.append("noncomputable def gsB : List (List Nat) := [ix [] gsB_0 0, ix [] gsB_1 0, ix [] gsB_2 0, ix [] gsB_2 1, ix [] gsB_1 1, ix [] gsB_0 1, ix [] gsB_6 0, ix [] gsB_7 0, ix [] gsB_8 0, ix [] gsB_8 1, ix [] gsB_7 1, ix [] gsB_6 1]")
o.append("theorem gt3_nil : gt3 [] = [] := rfl\ntheorem gt4_nil : gt4 [] = [] := rfl")
o.append("theorem gtab1a_eq : gtab1a = tab1a.map fun l => l.map gt3 := by\n  simp only [gtab1a, tab1a, List.map_cons, List.map_nil, gt3_nil, "+", ".join(g(x)+".eq" for x in A)+"]")
o.append("theorem gtab1b_eq : gtab1b = tab1b.map fun l => l.map gt3 := by\n  simp only [gtab1b, tab1b, List.map_cons, List.map_nil, gt3_nil, "+", ".join(g(x)+".eq" for x in B)+"]")
o.append("theorem gtab2_eq : gtab2 = tab2.map gt4 := by\n  simp only [gtab2, tab2, List.map_cons, List.map_nil, gt4_nil, "+", ".join(g(x)+".eq" for x in C)+"]")
o.append("theorem gsA_eq : gsA = tab (symA dd_0) gap_12 := by\n  simp only [gsA, "+", ".join(f"← gsA_{a}.eq" for a,b in teile)+"]\n  rfl")
o.append("theorem gsB_eq : gsB = tab (symB dd_1) gap_12 := by\n  simp only [gsB, "+", ".join(f"← gsB_{a}.eq" for a,b in teile)+"]\n  rfl")
o.append("end BookCrossing.Flag"); schreibe("Tables","\n".join(o)+"\n")
