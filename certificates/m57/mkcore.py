"""Erzeugt BookCrossing/K5/Core.lean und BookCrossing/K7/Core.lean (Typenlisten aus den exakten Rechnungen, Beweis aus einer Vorlage)."""
import sys, os, itertools
import numpy as np
from rand import lade
import schlupf
from schlupf import *
D=os.environ.get("LEANORDNER","../../BookCrossing")   # Ordner mit K5/Data2*.lean und K7/Data2*.lean
def daten(m):
    os.environ["EXTRA"]="8" if m==5 else "10"
    T,L,w,C,W,mu,val=lade(m); n=len(L); k=6; pi=[]
    for i in range(n):
        c=[j for j in range(k) if (C[i,:k]==C[j,:k]).all() or i==j]; pi.append(i if i<k else c[0])
    assert all(C[pi[i],pi[j]]<=C[i,j] for i in range(n) for j in range(n))
    F=Fall2(m); Tt=F.T; J=np.arange(F.N); key={(int(g),int(a)):i for i,(g,a) in enumerate(zip(F.G,F.A))}
    Cs=F.SELF[F.G,F.A].astype(object); Ld=F.kap*(2*F.u0*(F.DEN*Cs-F.NUM)+2*F.U*F.V); Qd=sum(e*(x*x) for e,x in zip(F.e,F.W)); D0=[i for i in range(F.N) if Ld[i]==Qd[i]]
    comp,d,null,CC=F.schlupf(D0,J); Z=null&comp
    def bild(g,a,turn,flip,p):
        f=Tt.F[a].tolist()
        if flip: f=f[::-1]; g=(m-g)%m
        f=f[-turn:]+f[:-turn] if turn else f; return ((g+turn)%m,Tt.NR[tuple(p[x] for x in f)])
    B={}
    for turn in range(m):
        for flip in (False,True):
            for p in itertools.permutations(range(3)):
                im=[bild(g,a,turn,flip,p) for g,a in L]
                if F.tau in im[:k]: B.setdefault(frozenset(im),im)
    ty=lambda g,a: (int(g),tuple(int(x) for x in Tt.F[a]))
    S=[ty(*L[i]) for i in range(k)]; bilder=[]; Bl=list(B.values())
    voll=[frozenset(key[x] for x in b if x in key) for b in Bl]
    uq=[[] for _ in Bl]; amb=[]
    for r,i in enumerate(D0):
        inn=[q for q,v in enumerate(voll) if i in v]; t=ty(F.G[i],F.A[i])
        N=frozenset(np.nonzero(Z[r])[0].tolist())
        if len(inn)==1: uq[inn[0]].append(t); assert N==voll[inn[0]]
        else: amb.append(t)
    near=[]
    for q,im in enumerate(Bl):
        assert len(voll[q])==len(im)
        tab=sorted((ty(*im[i]),S[pi[i]]) for i in range(n)); near.append(tab)
    A=F.Cmat([key[(g,Tt.NR[f])] for g,f in amb],[key[(g,Tt.NR[f])] for g,f in amb])
    return S,[int(x) for x in w[:k]],uq,amb,near,A
def mk(t): return "mk %d "%t[0]+" ".join(map(str,t[1]))
def nm(t): return "%d|%s"%(t[0],"".join(map(str,t[1])))
FORM={5:(1,1,[1],{(0,(0,0,1,1,2)):[1],(0,(0,1,1,1,2)):[0],(0,(0,1,1,2,2)):[-1]}),
      7:(3432,6864,[1144,143,33,24,1560],None)}
if __name__=="__main__":
    for m in (5,7):
        S,w,uq,amb,near,A=daten(m); print("m",m,"S",[nm(t) for t in S],w); print("mehrdeutig",[nm(t) for t in amb]); print(A)
        for q in range(len(uq)): print(q,"eindeutig",[nm(t) for t in uq[q]],"N",[(nm(a),nm(b)) for a,b in near[q]])
        import pickle; pickle.dump((S,w,uq,amb,near,A),open(f"daten{m}.pkl","wb"))
