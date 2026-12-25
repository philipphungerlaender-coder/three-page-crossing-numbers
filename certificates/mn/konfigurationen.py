"""Flaggenalgebra fuer k-Seiten-Zeichnungen von K_{m,n} im Grenzfall m,n -> unendlich, mit voller Symmetrie
(Drehung, Spiegelung, Farben, bei p=r auch Tausch von a und b). Farben, die an den Wurzeln nicht vorkommen, werden gemittelt."""
import itertools, sys, time, math, numpy as np
def normal(D,k):
    p,r,n=D.shape; mp=np.full((k,n),-1,np.int64); nx=np.zeros(n,np.int64); code=np.zeros(n,np.int64); I=np.arange(n)
    for a in range(p):
        for b in range(r):
            d=D[a,b].astype(np.int64); neu=mp[d,I]<0; mp[d[neu],I[neu]]=nx[neu]; nx+=neu; code=code*k+mp[d,I]
    return code
class Flag:
    def __init__(s,p,r,k,tausch=None):
        s.p,s.r,s.k=p,r,k; s.tausch=(p==r) if tausch is None else tausch; n=p+r
        nc=k**(p*r); ix=np.arange(nc); dig=np.empty((p,r,nc),np.int8)
        for a in range(p):
            for b in range(r): dig[a,b]=(ix//k**((p*r-1)-(a*r+b)))%k
        mx=np.full(nc,-1,np.int8); ok=np.ones(nc,bool)
        for a in range(p):
            for b in range(r): d=dig[a,b]; ok&=d<=mx+1; mx=np.maximum(mx,d)
        dig=dig[:,:,ok]; s.konf=[]
        words=set()
        def bilder(w):
            """alle Symmetrien, die w auf ein Wort w2 abbilden: (w2, neue Reihenfolge der a, der b, getauscht)"""
            for sw in ((0,1) if s.tausch else (0,)):
                for re in (0,1):
                    for sh in range(n):
                        # neue Position i kommt von alter Position q(i)
                        q=[(sh-i)%n if re else (sh+i)%n for i in range(n)]; w2=tuple((w[x]^sw) for x in q)
                        yield w2,q,sw
        for S in itertools.combinations(range(n),p):
            w=tuple(0 if i in S else 1 for i in range(n)); words.add(min(b[0] for b in bilder(w)))
        for w in sorted(words):
            pa=[i for i,x in enumerate(w) if x==0]; pb=[i for i,x in enumerate(w) if x==1]; keep=np.ones(dig.shape[2],bool); code=normal(dig,k)
            for w2,q,sw in bilder(w):
                if w2!=w: continue
                na=[q[i] for i in pa]; nb=[q[i] for i in pb]     # alte Positionen der neuen a bzw. b
                if sw: D2=np.array([[dig[pa.index(y),pb.index(x)] for y in nb] for x in na])
                else: D2=np.array([[dig[pa.index(x),pb.index(y)] for y in nb] for x in na])
                keep&=code<=normal(D2,k)
            s.konf.append((w,pa,pb,dig[:,:,keep]))
        s.off=np.cumsum([0]+[c[3].shape[2] for c in s.konf]); s.N=int(s.off[-1]); s.c=np.zeros(s.N)
        kr=lambda e,f:(min(e)<f[0]<max(e))!=(min(e)<f[1]<max(e))
        for q,(w,pa,pb,D) in enumerate(s.konf):
            v=np.zeros(D.shape[2]); z=0
            for a,a2 in itertools.combinations(range(p),2):
                for b,b2 in itertools.combinations(range(r),2):
                    z+=1
                    if kr((pa[a],pb[b]),(pa[a2],pb[b2])): v+=D[a,b]==D[a2,b2]
                    if kr((pa[a],pb[b2]),(pa[a2],pb[b])): v+=D[a,b2]==D[a2,b]
            s.c[s.off[q]:s.off[q+1]]=v/z
    def bloecke(s,p0,r0,p1,r1,voll=True):
        """Typen mit p0 a-Wurzeln, r0 b-Wurzeln; Erweiterung um p1 a und r1 b (auch 2 moeglich, dann ungeordnet)"""
        k=s.k; n=s.p+s.r; perms=list(itertools.permutations(range(k))); roh={}
        for q,(w,pa,pb,D0) in enumerate(s.konf):
            N=D0.shape[2]; I=np.arange(N)
            for sw in ((0,1) if s.tausch else (0,)):
                P,R=(pb,pa) if sw else (pa,pb); DS=D0.transpose(1,0,2) if sw else D0
                for re in (0,1):
                    PP=[(-x)%n for x in P] if re else P; RR=[(-x)%n for x in R] if re else R
                    for A in itertools.permutations(range(s.p)):
                        ra,xa,ya=A[:p0],A[p0:p0+p1],A[p0+p1:p0+2*p1]
                        if p1==2 and (xa[0]>xa[1] or ya[0]>ya[1]): continue
                        for B in itertools.permutations(range(s.r)):
                            rb,xb,yb=B[:r0],B[r0:r0+r1],B[r0+r1:r0+2*r1]
                            if r1==2 and (xb[0]>xb[1] or yb[0]>yb[1]): continue
                            wz=[(PP[a],0,i) for i,a in enumerate(ra)]+[(RR[b],1,i) for i,b in enumerate(rb)]
                            if wz:
                                st=wz[0][0]; f=lambda t:(t-st)%n; o=sorted(wz,key=lambda t:f(t[0])); wort=tuple(t[1] for t in o)
                                if [t[2] for t in o if t[1]==0]!=list(range(p0)) or [t[2] for t in o if t[1]==1]!=list(range(r0)): continue
                                gr=[f(t[0]) for t in o]
                            else: f=None; gr=[]; wort=()
                            for pi in perms:
                                D=np.array(pi,np.int64)[DS]; tc=np.zeros(N,np.int64); okk=np.ones(N,bool); mx=np.full(N,-1)
                                for a in ra:
                                    for b in rb: d=D[a,b]; okk&=d<=mx+1; mx=np.maximum(mx,d); tc=tc*k+d
                                if not okk.any(): continue
                                def flagge(xa,xb):
                                    alle=[(PP[a],0,a) for a in xa]+[(RR[b],1,b) for b in xb]
                                    if gr:
                                        alle.sort(key=lambda t:f(t[0])); lg=tuple((sum(1 for g in gr if g<f(t[0])),t[1]) for t in alle)
                                        reih=[alle]
                                    else: raise NotImplementedError
                                    code=np.zeros(N,np.int64)
                                    for t in alle:
                                        if t[1]==0:
                                            for b in rb: code=code*k+D[t[2],b]
                                        else:
                                            for a in ra: code=code*k+D[a,t[2]]
                                    for t in alle:
                                        for u in alle:
                                            if t[1]==0 and u[1]==1: code=code*k+D[t[2],u[2]]
                                    return lg,code
                                l1,c1=flagge(xa,xb); l2,c2=flagge(ya,yb)
                                for t in np.unique(tc[okk]):
                                    sel=np.where(okk&(tc==t))[0]; roh.setdefault((wort,int(t)),[]).append((l1,l2,c1[sel],c2[sel],s.off[q]+sel))
        nfl=k**(p1*r0+r1*p0+p1*r1); out=[]
        for key,L in sorted(roh.items()):
            fl={}; I=[];J=[];K=[]
            for l1,l2,c1,c2,kk in L:
                I.append(fl.setdefault(l1,len(fl))*nfl+c1); J.append(fl.setdefault(l2,len(fl))*nfl+c2); K.append(kk)
            I=np.concatenate(I);J=np.concatenate(J);K=np.concatenate(K); u=np.arange(len(fl)*nfl) if voll else np.unique(np.concatenate([I,J])); I=np.searchsorted(u,I); J=np.searchsorted(u,J); m=len(u)
            z=K.astype(np.int64)*m*m+np.minimum(I,J)*m+np.maximum(I,J); zz,cnt=np.unique(z,return_counts=True)
            inv={v:kk for kk,v in fl.items()}; flaggen=[(inv[int(x)//nfl],int(x)%nfl) for x in u]
            out.append(dict(typ=key,flaggen=flaggen,n=m,K=zz//(m*m),I=(zz//m)%m,J=zz%m,v=cnt.astype(float)))
        # Typen, die durch Drehung der Wurzelnummerierung zusammenfallen, bleiben (harmlos doppelt)
        return out
