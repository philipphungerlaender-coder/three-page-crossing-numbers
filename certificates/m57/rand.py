"""Typen mit (Cw)_y = mu: Kosten, Ordnung in den Luecken, quadratische Form nach Elimination des Traegers."""
import numpy as np, itertools, sys
from grund import *
np.set_printoptions(linewidth=200)
def lade(m):
    T=Typen(m); S,W,mu=SOL[m]; S=[(g,T.NR[tuple(map(int,f))],w) for g,f,w in S]; val=np.zeros((m,T.K),dtype=np.int64)
    for g in range(m):
        for (h,b,wt) in S: val[g]+=wt*(T.C(g,h,None,[b])[:,0] if g<=h else T.C(h,g,[b],None)[0])
    E=[(int(g),int(a)) for g,a in np.argwhere(val==mu) if (g,a) not in [(x,y) for x,y,_ in S]]
    L=[(g,a) for g,a,_ in S]+E; w=np.array([x[2] for x in S]+[0]*len(E))
    C=np.array([[T.C(g,h,[a],[b])[0,0] if g<=h else T.C(h,g,[b],[a])[0,0] for h,b in L] for g,a in L]); return T,L,w,C,W,mu,val
if __name__=="__main__":
    for m in (5,7):
        T,L,w,C,W,mu,val=lade(m); k=6; n=len(L)
        print("m",m); print([(g,"".join(map(str,T.F[a]))) for g,a in L]); print(C)
        print("naechstgroesserer Wert von (Cw)_y:",np.unique(val.ravel())[:5])
        # Reihenfolge in den Luecken
        for g in sorted({x[0] for x in L}):
            I=[i for i in range(n) if L[i][0]==g]; pref=[]
            for i,j in itertools.permutations(I,2):
                # i vor j auf dem Spine: i liegt links von j; tab(g,g,1): erster bei 10g-5, zweiter bei 10g-4
                c1=sum(T.tab(g,g,1)[T.SETS[p][L[i][1]],T.SETS[p][L[j][1]]] for p in range(3))
                if c1==C[i,j]: pref.append((i,j))
            ok=[]
            for perm in itertools.permutations(I) if len(I)<=8 else []:
                if all((perm[a],perm[b]) in pref for a in range(len(perm)) for b in range(a+1,len(perm))): ok.append(perm)
            print("Luecke",g,"Typen",I,"zulaessige Reihenfolgen",len(ok),ok[:2])
        # Form auf Summe 0: Elimination
        D=np.zeros((n,n-1)); 
        for i in range(n-1): D[i,i]=1; D[n-1,i]=-1
        # Variablen: Extras e (>=0), Traeger frei mit Summe -sum e
        A=C.astype(float); S=range(k); X=range(k,n)
        # min ueber z in R^6, 1z=-1e: Lagrange
        M=np.block([[A[:k,:k],np.ones((k,1))],[np.ones((1,k)),np.zeros((1,1))]]); B=np.vstack([A[:k,k:],np.ones((1,n-k))])
        Z=-np.linalg.solve(M,B)[:k]; V=np.vstack([Z,np.eye(n-k)]); Q=V.T@A@V
        print("Schurform auf den Zusatztypen:"); print(np.round(Q,3)); print("Eigenwerte",np.round(np.linalg.eigvalsh(Q),4))
