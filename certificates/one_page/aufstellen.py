"""Stellt die Ungleichungen des semidefiniten Programms auf und speichert sie in bedingungen.npz (rund eine Minute, 200 MB).

Fuer jedes Wort w (bis auf Symmetrie) und jeden Graphen g (bis auf die Symmetrien des Wortes) lautet die Bedingung
    k^3 c(g) - S(g) - sum_o u_o (Anteil der Kanten der Bahn o in g - 1/k) >= ziel,
c(g) = Kreuzungen/36, S(g) = Summe aller Terme <Q_P, Flagge x Flagge>, u_o freie Zahlen je Kantenbahn. Addiert man sie fuer die k Seiten einer Zeichnung,
fallen die u_o weg, und die Zahl der Kreuzungen ist asymptotisch mindestens ziel/(4k^2) m^2 n^2.
Je Bahn von Mustern P gibt es nur eine Matrix Q_P (15 Stueck, 640 x 640), die anderen Muster erhaelt man durch die Symmetrien."""
import numpy as np
from geometrie import *
GR=np.arange(65536); BIT=((GR[None,:]>>np.arange(16)[:,None])&1).astype(np.int64)
def bahnen():
    """Vertreter der Bahnen und zu jedem Muster (Bahn, Abbildung der Flaggen auf die des Vertreters)"""
    S=muster_symmetrien(); rest=[(t,r) for t in (0,1) for r in range(16)]; V=[]; ab={}
    while rest:
        P=rest[0]; V.append(P)
        for Q in list(rest):
            if (Q,P) in S: ab[Q]=(len(V)-1,np.array(min(S[Q,P]))); rest.remove(Q)
    return V,ab,S
def aufstellen():
    V,ab,S=bahnen(); K=[];POS=[];VAL=[];c=[];er=[];ec=[];ea=[];ne=0;off=0;wer=[]
    for w in range(10):
        B=list(bilder_wort(w))
        if min(v for v,_ in B)!=w: continue
        aut={e for v,e in B if v==w}; kl=np.full(65536,1<<20)
        for e in aut: kl=np.minimum(kl,sum(BIT[i]<<e[i] for i in range(16)))
        g=GR[kl==GR]; b=BIT[:,g]; N=len(g); X=sum(b[p]*b[q] for p,q in paare(w)); c.append(X/8/36); wer.append(np.stack([np.full(N,w),g]))
        anz={}
        for t,G,G2,sg in terme(w): anz[t,G,G2,tuple(sg)]=anz.get((t,G,G2,tuple(sg)),0)+1
        tab=np.zeros((2,16),np.int64); pm=np.zeros((2,16,640),np.int64)
        for (t,r),(i,p) in ab.items(): tab[t,r]=i; pm[t,r]=p
        Z=[];A=[]; H=[np.array(sorted(S[P,P])) for P in V]   # die Koeffizienten werden ueber die Symmetrien des Musters gemittelt (H[i]: Abbildungen der Flaggen)
        for (t,G,G2,sg),m in anz.items():
            u=sum(b[sg[n]]<<n for n in range(5)); v=sum(b[sg[5+n]]<<n for n in range(5)); r=sum(b[sg[10+n]]<<n for n in range(4)); i=pm[t,r,u+32*G]; j=pm[t,r,v+32*G2]; o=tab[t,r]
            for q in range(len(V)):
                n=np.where(o==q)[0]
                for h in H[q]: i2,j2=h[i[n]],h[j[n]]; Z.append((n<<33)|(q*409600+np.minimum(i2,j2)*640+np.maximum(i2,j2))); A.append(np.full(len(n),m/len(H[q])))
        Z=np.concatenate(Z); A=np.concatenate(A); zz,inv=np.unique(Z,return_inverse=True); K.append(off+(zz>>33)); POS.append((zz&((1<<33)-1)).astype(np.int32)); VAL.append(np.bincount(inv,weights=A).astype(np.float32))
        ob={}
        for e in range(16): ob.setdefault(min(h[e] for h in aut),[]).append(e)
        for o,L in ob.items(): er.append(off+np.arange(N)); ec.append(np.full(N,ne)); ea.append(b[L].mean(0)); ne+=1
        off+=N; print("Wort",w,WORTE[w],"Graphen",N,"Kantenbahnen",len(ob),"Eintraege",len(zz),flush=True)
    K=np.concatenate(K); ptr=np.searchsorted(K,np.arange(off+1)); np.savez('bedingungen.npz',c=np.concatenate(c),ptr=ptr,pos=np.concatenate(POS),val=np.concatenate(VAL),er=np.concatenate(er),ec=np.concatenate(ec),ea=np.concatenate(ea),n=len(V),wer=np.concatenate(wer,1)); print("Bedingungen",off,"Eintraege",len(K),"freie Zahlen",ne)
if __name__=="__main__": aufstellen()
