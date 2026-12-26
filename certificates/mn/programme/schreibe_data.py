"""Exakte Tabellen (tab2.pkl) -> Flag/Data.lean. Aufruf: tab.pkl zielordner"""
import sys,pickle,numpy as np
def zeile(X): return "["+", ".join("0x%x"%sum((int(v)+32768)<<(16*k) for k,v in enumerate(z)) for z in X)+"]"
def main(d,z):
    d=pickle.load(open(d,'rb')); A=d['A']; assert A%18==0; T=d['T']; K=d.get('KS',0); cB=A//18+K
    o=["/-! Certificate for the general lower bound: integer functions on the flags with roots `a a a b b` (`tab1a`), `a a b a b` (`tab1b`), `a b b b b` (`tab2`) and `a b b` (`tab3`).\nEvery number packs the values `u + 2 ^ 15` (16 bits each) for all choices of the pages at the further vertices; every row contains one number for each position of these vertices. -/","namespace BookCrossing.Flag\nset_option maxRecDepth 16384\n",f"def cA : Nat := {A}",f"def cB : Nat := {cB}",*( [f"def cP : Nat := {6*K}",f"def cQ : Nat := {9*K}",f"/-- factor of the square; `cA`, `cB`, `cP` and `cQ` are chosen such that the terms with `cK` give a square -/\ndef cK : Nat := {K}\n"] if K else ["def cP : Nat := 0","def cQ : Nat := 0\n"])]
    name=lambda k,w,p: f"d{'ab'[w]}_{p}" if k==(3,2) else f"dc_{p}" if k==(1,4) else f"dd_{p}"; R={}
    for k in ((3,2),(1,4),(1,2)):
        for (kk,w,p),(h,c,ng,nd) in sorted(T.items(),key=lambda x:(x[0][1],x[0][2])):
            if kk!=k: continue
            X=np.concatenate([h,c]).reshape(-1,ng,nd); assert np.abs(X).max()<32768; R[(k,w,p)]=len(X); o.append(f"def {name(k,w,p)} : List (List Nat) := [\n  "+",\n  ".join(zeile(x) for x in X)+"]")
    g=lambda k,w,p: name(k,w,p) if (k,w,p) in R else "[]"
    for w in (0,1): o.append(f"\ndef tab1{'ab'[w]} : List (List (List (List Nat))) := [\n  "+",\n  ".join("["+", ".join(g((3,2),w,i*27+j) for j in range(27))+"]" for i in range(9))+"]")
    o.append("\ndef tab2 : List (List (List Nat)) := ["+", ".join(g((1,4),0,p) for p in range(27))+"]"); o.append("def tab3 : List (List (List Nat)) := ["+", ".join(g((1,2),0,p) for p in range(2))+"]\nend BookCrossing.Flag"); s="\n".join(o)+"\n"; open(z+"/Data.lean","w").write(s); print("Data.lean",len(s),"Zeichen; groesste Zeilenzahl",{k:max(v for (kk,w,p),v in R.items() if kk==k) for k in ((3,2),(1,4),(1,2))},'Bloecke',{k:sum(1 for x in R if x[0]==k) for k in ((3,2),(1,4),(1,2))})
if __name__=="__main__": main(*sys.argv[1:3])
