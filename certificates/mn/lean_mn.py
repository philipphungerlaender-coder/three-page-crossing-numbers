"""Tabellen -> BookCrossing/Flag/Data.lean. Aufruf: tabellen.txt cA cB cP cQ zielordner"""
import sys,numpy as np
def lies(d):
    T={}; f=open(d).read().split('\n'); i=0
    while i<len(f) and f[i].strip():
        a,w,p,m=map(int,f[i].split()); T[(a,w,p)]=[list(map(int,z.split())) for z in f[i+1:i+1+m]]; i+=1+m
    return T
def zeile(x,nd): return "["+", ".join("0x%x"%sum((v+32768)<<(16*k) for k,v in enumerate(x[g:g+nd])) for g in range(0,len(x),nd))+"]"
def main(d,cA,cB,cP,cQ,z):
    T=lies(d); o=["/-! Certificate for the general lower bound: integer functions on the flags with roots `a a a b b` (`tab1a`), `a a b a b` (`tab1b`), `a b b b b` (`tab2`) and `a b b` (`tab3`).\nEvery number packs the values `u + 2 ^ 15` (16 bits each) for all choices of the pages at the further vertices; every row contains one number for each position of these vertices. -/","namespace BookCrossing.Flag\n",f"def cA : Nat := {cA}",f"def cB : Nat := {cB}",f"def cP : Nat := {cP}",f"def cQ : Nat := {cQ}\n"]
    nd={1:27,2:81,3:81}; name=lambda a,w,p:f"d{'ab'[w]}_{p}" if a==1 else f"dc_{p}" if a==2 else f"dd_{p}"
    for (a,w,p),X in T.items(): o.append(f"def {name(a,w,p)} : List (List Nat) := [\n  "+",\n  ".join(zeile(x,nd[a]) for x in X)+"]")
    g=lambda a,w,p: name(a,w,p) if (a,w,p) in T and T[(a,w,p)] else "[]"
    for w in (0,1): o.append(f"\ndef tab1{'ab'[w]} : List (List (List (List Nat))) := [\n  "+",\n  ".join("["+", ".join(g(1,w,i*27+j) for j in range(27))+"]" for i in range(9))+"]")
    o.append("\ndef tab2 : List (List (List Nat)) := ["+", ".join(g(2,0,p) for p in range(27))+"]"); o.append("def tab3 : List (List (List Nat)) := ["+", ".join(g(3,0,p) for p in range(2))+"]\nend BookCrossing.Flag"); s="\n".join(o)+"\n"; open(z+"/Data.lean","w").write(s); print("Data.lean",len(s),"Zeichen")
if __name__=="__main__": main(sys.argv[1],*map(int,sys.argv[2:6]),sys.argv[6])
