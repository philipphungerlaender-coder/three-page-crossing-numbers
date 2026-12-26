"""Aus der numerischen Loesung (R je Typ) die ganzzahligen Tabellen. Aufruf: loesung.npz mu(als Bruch) cA g(als Bruch) tabellen.txt
Zeile u = gerundet( sqrt(72*cA*sc) * R ). Mit H = cA*g, aufgerundet, ist cP = cQ = 3*H und cB = cA*mu/2 - 2*H."""
import sys,os,numpy as np
from fractions import Fraction
from nlf import *
def gg(g,h,b): return 2*g+(0 if b else 1) if g==h else 6+2*g+(0 if h==(g+1)%3 else 1)
def index(t,lg,code):
    """Stelle im Lean-Datensatz: (Luecke, Ziffer)"""
    if t[:2]==(3,2): return lg[0][0]-1,code
    if t[:2]==(1,4): return lg[0][0]-1,code
    (g1,t1),(g2,t2)=lg; d=[(code//3**(3-i))%3 for i in range(4)]
    if t1==0: a0,a1,b,c_=d[0],d[1],d[2],d[3]; ga,gb,first=g1-1,g2-1,True
    else: b,a0,a1,c_=d[0],d[1],d[2],d[3]; ga,gb,first=g2-1,g1-1,False
    return gg(ga,gb,first),27*a0+9*a1+3*b+c_
def tabellen(R,rk,cA,schwelle=0):
    """dict: (3,2): {(w,pat): u[r,5,27]}, (1,4): {pat: u[r,5,81]}, (1,2): {pat: u[r,12,81]}"""
    op=Op(rk); T={(3,2):{},(1,4):{},(1,2):{}}; mx=0
    for t,b in enumerate(bl):
        m=b['n']; A=R[op.oR[t]:op.oR[t]+m*rk[t]].reshape(m,rk[t]); U,S,_=np.linalg.svd(A,full_matrices=False); A=U*S; u=A*np.sqrt(72*cA*b['sc']); k=b['t'][:2]; ng,nd={(3,2):(5,27),(1,4):(5,81),(1,2):(12,81)}[k]; X=np.zeros((rk[t],ng,nd))
        for i,(lg,code) in enumerate(b['flaggen']): g,d=index(b['t'],lg,code); X[:,g,d]=u[i]
        mx=max(mx,np.abs(X).max()); X=np.rint(X).astype(np.int64); X=X[np.abs(X).max((1,2))>schwelle]; wort,tc=b['typ']
        if k==(3,2): T[k][({(0,0,0,1,1):0,(0,0,1,0,1):1}[wort],tc)]=X
        else: T[k][tc]=X
    return T,mx
def speichere(T,datei):
    """Textformat fuer pruefe_schnell.cpp und lean_mn.py"""
    with open(datei,'w') as f:
        for (w,p),X in T[(3,2)].items(): f.write(f"1 {w} {p} {len(X)}\n"+"\n".join(" ".join(map(str,x.ravel())) for x in X)+"\n")
        for p,X in T[(1,4)].items(): f.write(f"2 0 {p} {len(X)}\n"+"\n".join(" ".join(map(str,x.ravel())) for x in X)+"\n")
        for p,X in T[(1,2)].items(): f.write(f"3 0 {p} {len(X)}\n"+"\n".join(" ".join(map(str,x.ravel())) for x in X)+"\n")
if __name__=="__main__":
    y=np.load(sys.argv[1]); mu=Fraction(sys.argv[2]); cA=int(sys.argv[3]); H=-((-cA*Fraction(sys.argv[4]))//1); aus=sys.argv[5]; rk=[int(x) for x in y['rk']]; T,mx=tabellen(y['R'],rk,cA); cB=int(cA*mu/2)-2*H
    print("groesster Eintrag",mx,"Zeilen",{k:sum(len(x) for x in v.values()) for k,v in T.items()},"Typen",{k:len(v) for k,v in T.items()},"Zahlen",sum(x.size for v in T.values() for x in v.values())); print("cA cB cP cQ:",cA,cB,3*H,3*H)
    speichere(T,aus)
