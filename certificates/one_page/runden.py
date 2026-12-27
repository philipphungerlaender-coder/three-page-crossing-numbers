"""Rundet eine Loesung von loese.cpp auf ganze Zahlen mit 16 Bit, berechnet die Gewichte und Konstanten mit linearen Programmen und schreibt die Lean-Datei.
Aufruf: python3 runden.py loesung.bin N0 zeilen [Data<k>.lean]        N0 = 0: ohne die Terme mit E

Ergebnis je Reihenfolge w: ganze Zahlen w_e und D mit  A X(g) + D >= S(g) + sum_{e in g} w_e + E Y(g)  fuer alle 65536 Graphen g (exakt geprueft),
sum_e w_e >= k D + 576 B und A <= 2 E N0. Die Konstante im Satz ist (k B + 2 E) / (2 k A).
Vor dem Runden werden die Zeilen je Muster so gedreht, dass der groesste Eintrag moeglichst klein ist. Das aendert die Quadrate nicht, erlaubt aber einen groesseren Massstab."""
import sys,numpy as np
from scipy.optimize import linprog
from geometrie import *
GR=np.arange(1<<16); BIT=np.array([(GR>>e)&1 for e in range(16)],np.int64)
TERME=[terme(w) for w in range(10)]; XG=[sum(BIT[a]*BIT[b] for a,b in paare(w)) for w in range(10)]
YG=24*sum(BIT[4*i+j]*BIT[4*i+jj] for i in range(4) for j in range(4) for jj in range(j+1,4))+24*sum(BIT[4*i+j]*BIT[4*ii+j] for j in range(4) for i in range(4) for ii in range(i+1,4))

def lade(datei):
    """V[(t,r)]: Zeilen x 640 fuer alle 32 Muster (Haupttyp)"""
    a=np.fromfile(datei,np.float32); k,r,ziel,_=a[:4]; r=int(r); F=a[4:4+2*16*640*r].reshape(2,16,640,r).astype(float); return {(t,x):F[t,x].T for t in range(2) for x in range(16)},int(round(k)),float(ziel)
def kuerze(V,r):
    """behaelt die r groessten Hauptachsen je Muster"""
    W={}
    for P,f in V.items(): U,s,Vt=np.linalg.svd(f,full_matrices=False); W[P]=s[:r,None]*Vt[:r]
    return W
def drehe(f,versuche=4,seed=0):
    """Q f mit einer Drehung Q, so dass der groesste Eintrag klein wird (Abstieg fuer die p-Norm mit wachsendem p, von zufaelligen Drehungen aus)"""
    R=f.shape[0]; rng=np.random.default_rng(seed); best=(np.abs(f).max(),np.eye(R)); f0=f/np.linalg.norm(f,axis=0).max()
    for _ in range(versuche):
        Q,_r=np.linalg.qr(rng.normal(size=(R,R))); Y=Q@f0; t=0.3
        for p in (6,10,16,28,48,80):
            def norm(Y): m=np.abs(Y).max(); return m*np.sum((np.abs(Y)/m)**p)**(1/p)
            v=norm(Y)
            for it in range(120):
                m=np.abs(Y).max(); G=((np.abs(Y)/m)**(p-1)*np.sign(Y))@Y.T; S=G-G.T; n=np.linalg.norm(S)
                if n<1e-9: break
                S/=n; gut=False
                for _t in range(12):
                    U=np.linalg.solve(np.eye(R)+t/2*S,np.eye(R)-t/2*S); Y2=U@Y; v2=norm(Y2)
                    if v2<v: gut=True; break
                    t*=0.5
                if not gut: t=0.05; break
                fertig=v-v2<1e-6*v; Y=Y2; Q=U@Q; v=v2; t=min(t*1.6,1.0)
                if fertig: break
        Q,_r=np.linalg.qr(Q); Q=Q*np.sign(np.diag(_r)); m=np.abs(Q@f).max()
        if m<best[0]: best=(m,Q)
    return best[1]@f
def quadrate(V):
    """S(g) fuer alle Graphen, je Reihenfolge"""
    T=[np.stack([V[t,r].T@V[t,r] for r in range(16)]) for t in (0,1)]; out=[]
    for w in range(10):
        s=np.zeros(65536,T[0].dtype); cache={}
        for t,g,h,sg in TERME[w]:
            key=(t,g,h,tuple(sg))
            if key not in cache: u=sum(BIT[sg[n]]<<n for n in range(5)); v=sum(BIT[sg[5+n]]<<n for n in range(5)); r=sum(BIT[sg[10+n]]<<n for n in range(4)); cache[key]=T[t][r,u+32*g,v+32*h]
            s+=cache[key]
        out.append(s)
    return out
def gewichte(A,E,S,k):
    """je Reihenfolge: groesstes sum w_e - k D mit A X + D >= S + w(g) + E Y fuer alle Graphen (lineares Programm mit wachsender Auswahl der Ungleichungen)"""
    out=[]
    for w in range(10):
        s=A*XG[w]-E*YG-S[w]; ak=np.unique(np.concatenate([np.argsort(s)[:3000],np.random.default_rng(0).integers(0,65536,1000)])); sk=max(1.0,np.abs(s).max())
        while True:
            x=linprog(np.concatenate([-np.ones(16),[k]]),A_ub=np.hstack([BIT[:,ak].T,-np.ones((len(ak),1))]).astype(float),b_ub=s[ak]/sk,bounds=[(-10,10)]*17,method='highs').x*sk; v=x[:16]@BIT-x[16]-s; neu=np.where(v>1e-7*sk)[0]
            if len(neu)==0: break
            ak=np.unique(np.concatenate([ak,neu[np.argsort(-v[neu])[:3000]]]))
        out.append(x)
    return out
def runden(V,k,N0,groesste=32767):
    s=groesste/max(np.abs(v).max() for v in V.values()); I={}
    for P,v in V.items(): i=np.rint(v*s).astype(np.int64); I[P]=np.vstack([i,np.zeros((-len(i)%3,640),np.int64)])
    A=int(round(s*s*k**3/144)); E=-(-A//(2*N0)) if N0 else 0; S=quadrate(I); G=gewichte(float(A),float(E),[x.astype(float) for x in S],k); wt=[];dd=[];b=[]
    for w in range(10): x=np.rint(G[w][:16]).astype(np.int64); D=max(int((S[w]+x@BIT+E*YG-A*XG[w]).max()),0); wt.append(x); dd.append(D); b.append((int(x.sum())-k*D)//576)
    return dict(V=I,A=A,B=min(b),E=E,wt=wt,dd=dd,k=k)
def zahl(i):
    """drei Zeilen als eine Zahl: der Eintrag z der Zeile n steht, um 32768 verschoben, in den Bits 48z+16n bis 48z+16n+15"""
    return hex(sum((int(i[n,z])+32768)<<(48*z+16*n) for z in range(640) for n in range(3)))
def baum(L,d,o=0): return L[o] if d==0 else "("+baum(L,d-1,o)+(",\n" if d>3 else ", ")+baum(L,d-1,o+(1<<(d-1)))+")"
def lean(z,datei):
    n=f"C{z['k']}"; out=["import BookCrossing.OnePage.Terms",f"/-! Certificate for {z['k']} pages (generated by `runden.py`). -/","namespace BookCrossing.OnePage","open BookCrossing",""]
    for t,b in ((0,'a'),(1,'b')):
        for r in range(16): out.append(f"def {n}_{b}_{r} : List Nat := [\n"+",\n".join(zahl(z['V'][t,r][a:a+3]) for a in range(0,len(z['V'][t,r]),3))+"]")
        out.append(f"def {n}_{b} : T (List Nat) 4 :=\n{baum([f'{n}_{b}_{r}' for r in range(16)],4)}")
    pos=lambda x:"["+", ".join(str(max(int(t),0)) for t in x)+"]"
    out.append(f"def {n} : Cert where\n  A := {z['A']}\n  B := {z['B']}\n  E := {z['E']}\n  t := fun w => bif w then {n}_b else {n}_a\n  dd := {[int(d) for d in z['dd']]}\n  wp := ["+",\n    ".join(pos(x) for x in z['wt'])+"]\n  wn := ["+",\n    ".join(pos(-x) for x in z['wt'])+"]\nend BookCrossing.OnePage"); open(datei,'w').write("\n".join(out)+"\n")
if __name__=="__main__":
    V,k,ziel=lade(sys.argv[1]); N0,r=int(sys.argv[2]),int(sys.argv[3]); W={P:drehe(f) for P,f in kuerze(V,r).items()}; z=runden(W,k,N0); c=(k*z['B']+2*z['E'])/(2*k*z['A'])
    print(f"k = {k}, Ziel {ziel:.5f}, Zeilen {len(z['V'][0,0])}, groesster Eintrag {max(np.abs(v).max() for v in V.values()):.3f} -> {max(np.abs(v).max() for v in W.values()):.3f}: A = {z['A']}, B = {z['B']}, E = {z['E']}, Konstante {c:.8f} = {c*4*k*k:.5f} mal 1/(4k^2)",flush=True)
    if len(sys.argv)>4: lean(z,sys.argv[4])
