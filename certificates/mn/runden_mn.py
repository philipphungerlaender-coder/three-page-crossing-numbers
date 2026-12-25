"""Ganzzahliges Zertifikat in der Form der Lean-Definitionen; exakte Pruefung aller 20 x 3^9 Konfigurationen. Aufruf: SDP-Datei Bits Ausgabe"""
import sys, itertools, json, numpy as np
from kerne import *
def perm1(x0,x1,x2):
    pi={x0:0}
    if x1!=x0: pi[x1]=1
    elif x2!=x0: pi[x2]=1
    rest=[c for c in range(3) if c not in pi]; frei=[v for v in range(3) if v not in pi.values()]
    pi.update(zip(rest,frei)); return pi
def typ(x0,x1,x2):
    p=perm1(x0,x1,x2); return {(0,0,0):0,(0,0,1):1,(0,1,0):2,(0,1,1):3,(0,1,2):4}[(p[x0],p[x1],p[x2])]
REP=[(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)]
def fak(X,eps):
    e,V=np.linalg.eigh((X+X.T)/2); o=e>eps; return V[:,o]*np.sqrt(e[o])
def woerter():
    for S in itertools.combinations(range(6),3): yield list(S),[x for x in range(6) if x not in S]
f=np.array(list(itertools.product(range(3),repeat=9)),dtype=np.int64)   # f[:,3*i+j] = Farbe a_i b_j
n=len(f); D=f.reshape(n,3,3)
def gram_alle(U1c,U3c):
    """Q1[tau], Q3[t] exakt aus den ganzzahligen Vektoren (Lean-Definition)"""
    Q1=np.zeros((27,108,108),np.int64); Q3=np.zeros((3,162,162),np.int64)
    for x0,x1,x2 in itertools.product(range(3),repeat=3):
        pi=perm1(x0,x1,x2); P=np.array([g*27+9*pi[a]+3*pi[b]+pi[c] for g in range(4) for a in range(3) for b in range(3) for c in range(3)]); U=U1c[typ(x0,x1,x2)][P]; Q1[9*x0+3*x1+x2]=U@U.T
    for t in range(3):
        pi={t:0}; pi.update(zip([c for c in range(3) if c!=t],(1,2))); P=np.array([g*27+9*pi[a]+3*pi[b]+pi[c] for g in range(6) for a in range(3) for b in range(3) for c in range(3)]); U=U3c[P]; Q3[t]=U@U.T
    return Q1,Q3
def pruefe(Q1,Q3):
    """liefert je Wort (c9, T) ueber alle 3^9 Farben, T = Summe ueber alle 36 Umbenennungen"""
    aus=[]
    for pa,pb in woerter():
        T=np.zeros(n,np.int64); c9=np.zeros(n,np.int64)
        def t1(PA,PB,D):
            for j0 in range(3):
                i0,i1,i2=[p for p in itertools.permutations(range(3)) if cyc(PA[p[0]],PA[p[1]],PA[p[2]]) and cyc(PA[p[2]],PB[j0],PA[p[0]])][0]; tau=9*D[:,i0,j0]+3*D[:,i1,j0]+D[:,i2,j0]; fl=[]
                for j in range(3):
                    if j==j0: continue
                    b=PB[j]; g=0 if cyc(PA[i0],b,PA[i1]) else 1 if cyc(PA[i1],b,PA[i2]) else 2 if cyc(PA[i2],b,PB[j0]) else 3
                    fl.append(g*27+9*D[:,i0,j]+3*D[:,i1,j]+D[:,i2,j])
                T[:]+=2*Q1[tau,fl[0],fl[1]]
        t1(pa,pb,D); t1(pb,pa,D.transpose(0,2,1))
        for i0 in range(3):
            for j0 in range(3):
                A,B=pa[i0],pb[j0]; ia=[i for i in range(3) if i!=i0]; jb=[j for j in range(3) if j!=j0]
                def fl(i,j):
                    a,b=pa[i],pb[j]; ai=cyc(A,a,B); bi=cyc(A,b,B); g=(0 if cyc(A,a,b) else 1) if ai and bi else 2 if ai else 3 if bi else (4 if cyc(B,a,b) else 5)
                    return g*27+9*D[:,i,j0]+3*D[:,i0,j]+D[:,i,j]
                for x,y in ((0,1),(1,0)): T+=2*Q3[D[:,i0,j0],fl(ia[0],jb[x]),fl(ia[1],jb[y])]
        for a,a2 in itertools.combinations(range(3),2):
            for b,b2 in itertools.combinations(range(3),2):
                kr=lambda e,g:(min(e)<g[0]<max(e))!=(min(e)<g[1]<max(e))
                if kr((pa[a],pb[b]),(pa[a2],pb[b2])): c9+=D[:,a,b]==D[:,a2,b2]
                if kr((pa[a],pb[b2]),(pa[a2],pb[b])): c9+=D[:,a,b2]==D[:,a2,b]
        aus.append((c9,T))
    return aus
if __name__=="__main__":
    L,q,K=lade(sys.argv[1]); Q1,Q3,_=kerne(K); eps=1e-5; bits=int(sys.argv[2]); s=2**bits
    V1=[fak(Q1[9*a+3*b+c],eps) for a,b,c in REP]; V3=fak(Q3[0],eps); print("Raenge",[v.shape[1] for v in V1],V3.shape[1])
    U1c=[np.rint(v*s).astype(np.int64) for v in V1]; U3c=np.rint(V3*s).astype(np.int64); G1,G3=gram_alle(U1c,U3c); aus=pruefe(G1,G3); A=round(s*s/18); B=min((2*A*c9-T).min() for c9,T in aus)//36
    print("Bits",bits,"A",A,"B",B,"2B/A",2*B/A,"max|U|",max(np.abs(u).max() for u in U1c+[U3c]),flush=True)
    np.savez(sys.argv[3],U3=U3c,A=A,B=B,**{f"U1_{i}":u for i,u in enumerate(U1c)})
