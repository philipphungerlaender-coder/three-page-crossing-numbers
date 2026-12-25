"""Aus der SDP-Loesung (3,3,k=3) die Kerne Q1(tau; g,c; g',c') und Q3(t; g,c; g',c') in der Form herausziehen, die der Lean-Beweis verwendet. Direkter Aufruf: Vergleich mit dem SDP an 12 Konfigurationen."""
import sys, itertools, math, numpy as np
from loeser import *
def lade(datei):
    L=Loeser(3,3,3,[(3,1,0,1),(1,1,1,1)],laut=False); z=np.load(datei); q=L.psd(-z['U'])*float(z['rho']); K={}
    for b in L.bl:
        n=b['n']; X=np.zeros((n,n)); X[b['I'],b['J']]=q[b['off']:b['off']+b['L']]*b['f']; X=X+X.T-np.diag(np.diag(X)); K[b['typ']]=(X*b['sc'],{f:i for i,f in enumerate(b['flaggen'])})
    return L,q,K
def trans(wort,re,j,pi,lg,code,k=3):
    """Flagge unter der Umbenennung (re,j,pi) der Wurzeln; wie in gruppe()"""
    n=len(wort); ia=[i for i,x in enumerate(wort) if x==0]; ib=[i for i,x in enumerate(wort) if x==1]; p0,r0=len(ia),len(ib)
    o=[(j-i)%n if re else (j+i)%n for i in range(n)]; na=[x for x in o if wort[x]==0]; nb=[x for x in o if wort[x]==1]; alt_a={x:i for i,x in enumerate(ia)}; alt_b={x:i for i,x in enumerate(ib)}
    L=len(lg); nz=sum(r0 if t==0 else p0 for _,t in lg)+sum(1 for x in lg for y in lg if x[1]==0 and y[1]==1); dg=[(code//k**(nz-1-i))%k for i in range(nz)]; q=0; col=[]; ee={}
    for g,t in lg: m=r0 if t==0 else p0; col.append(dg[q:q+m]); q+=m
    for x in range(L):
        for y in range(L):
            if lg[x][1]==0 and lg[y][1]==1: ee[(x,y)]=dg[q]; q+=1
    if re: neu=[(((j-g)%n)+1,x) for x,(g,t) in enumerate(lg)]; ordn=sorted(range(L),key=lambda x:(neu[x][0],-x))
    else: neu=[(((g-1-j)%n)+1,x) for x,(g,t) in enumerate(lg)]; ordn=sorted(range(L),key=lambda x:(neu[x][0],x))
    lg2=tuple((neu[x][0],lg[x][1]) for x in ordn); c=0
    for x in ordn:
        if lg[x][1]==0:
            for b in nb: c=c*k+pi[col[x][alt_b[b]]]
        else:
            for a in na: c=c*k+pi[col[x][alt_a[a]]]
    for x in ordn:
        for y in ordn:
            if lg[x][1]==0 and lg[y][1]==1: c=c*k+pi[ee[(x,y)]]
    return lg2,c
LG3=[((1,0),(1,1)),((1,1),(1,0)),((1,0),(2,1)),((1,1),(2,0)),((2,0),(2,1)),((2,1),(2,0))]
def kerne(K):
    """Index: Q1[tau] 108x108 mit Flagge g*27+c (c = 9 c0 + 3 c1 + c2); Q3[t] 162x162 mit g*27+c, c = 9 chi(a',b0)+3 chi(a0,b')+chi(a',b')"""
    Q1=np.zeros((27,108,108)); Q3=np.zeros((3,162,162)); art1=[]
    w=(0,0,0,1)
    for tau in range(27):
        best,stab=typnormal(w,tau,3)
        for key,re,j,mp in stab:
            if key==best: break
        st=sum(1 for key,_,_,_ in typnormal(w,best[1],3)[1] if key==best)*math.factorial(3-len(mp)); pi=dict(mp); frei=[c for c in range(3) if c not in mp]; zi=[c for c in range(3) if c not in mp.values()]; pi.update(zip(frei,zi))
        X,ix=K[best]; P=[ix[trans(w,re,j,pi,((g+1,1),),c)] for g in range(4) for c in range(27)]; Q1[tau]=st*X[np.ix_(P,P)]; art1.append(best[1])
    w=(0,1); X,ix=K[((0,1),0)]
    for t in range(3):
        pi={t:0}; pi.update(zip([c for c in range(3) if c!=t],(1,2))); P=[]
        for g in range(6):
            for c in range(27):
                ca,cb,cc=c//9,(c//3)%3,c%3; lg=LG3[g]; d=[ca if x[1]==0 else cb for x in lg]+[cc]; code=d[0]*9+d[1]*3+d[2]; P.append(ix[trans(w,0,0,pi,lg,code)])
        Q3[t]=8*X[np.ix_(P,P)]      # Stabilisator: Farben 2 x Spiegelung 2 x Tausch 2
    return Q1,Q3,art1
def cyc(x,y,z): return (x<y<z) or (y<z<x) or (z<x<y)
def summen(PA,PB,chi,Q1,Q3):
    """S1,S2,S3 fuer eine Konfiguration: Positionen der a, b und Farbmatrix (Zahlen)"""
    def t1(PA,PB,chi):
        s=0
        for j0 in range(3):
            i0,i1,i2=[p for p in itertools.permutations(range(3)) if cyc(PA[p[0]],PA[p[1]],PA[p[2]]) and cyc(PA[p[2]],PB[j0],PA[p[0]])][0]
            tau=9*chi[i0][j0]+3*chi[i1][j0]+chi[i2][j0]; fl=[]
            for j in range(3):
                if j==j0: continue
                b=PB[j]; g=0 if cyc(PA[i0],b,PA[i1]) else 1 if cyc(PA[i1],b,PA[i2]) else 2 if cyc(PA[i2],b,PB[j0]) else 3
                fl.append(g*27+9*chi[i0][j]+3*chi[i1][j]+chi[i2][j])
            s+=2*Q1[tau][fl[0],fl[1]]
        return s
    S1=t1(PA,PB,chi); chT=[[chi[a][b] for a in range(3)] for b in range(3)]; S2=t1(PB,PA,chT); S3=0
    for i0 in range(3):
        for j0 in range(3):
            A,B=PA[i0],PB[j0]; ia=[i for i in range(3) if i!=i0]; jb=[j for j in range(3) if j!=j0]
            def fl(i,j):
                a,b=PA[i],PB[j]; ai=cyc(A,a,B); bi=cyc(A,b,B)
                if ai and bi: g=0 if cyc(A,a,b) else 1
                elif ai: g=2
                elif bi: g=3
                else: g=4 if cyc(B,a,b) else 5
                return g*27+9*chi[i][j0]+3*chi[i0][j]+chi[i][j]
            for x,y in ((0,1),(1,0)): S3+=2*Q3[chi[i0][j0]][fl(ia[0],jb[x]),fl(ia[1],jb[y])]
    return S1,S2,S3
if __name__=="__main__":
    L,q,K=lade(sys.argv[1]); Q1,Q3,art1=kerne(K); S=L.S; MQ=L.M0@q; rng=np.random.default_rng(1)
    for i in rng.integers(0,S.N,12):
        qn=np.searchsorted(S.off,i,'right')-1; w,pa,pb,D=S.konf[qn]; chi=D[:,:,i-S.off[qn]].astype(int).tolist(); s=summen(pa,pb,chi,Q1,Q3); print(i,''.join('ab'[x] for x in w),"SDP %.6f"%MQ[i],"Rollen %.6f"%sum(s),[round(x,4) for x in s])
