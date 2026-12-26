"""Grundlagen fuer m = 5 und 7: Typen, Kosten C, Loesung w, strikte Komplementaritaet, ganzzahliges Minimum auf dem Traeger."""
import itertools, sys
import numpy as np
SOL={5:([(1,"02211",33),(1,"02111",4),(1,"02110",26),(1,"02100",15),(3,"22012",1),(3,"20012",35)],114,71),
     7:([(2,"2001112",267),(2,"2001122",82),(3,"0011222",85),(3,"0011220",263),(6,"1120021",274),(6,"0120021",11)],982,1581)}
def alternate(x,y,u,v): return (min(x,y)<u<max(x,y))!=(min(x,y)<v<max(x,y))
class Typen:
    def __init__(s,m):
        s.m=m; s.F=np.array(list(itertools.product(range(3),repeat=m)),dtype=np.int64)      # f(0) ist die hoechste Stelle
        s.NR={tuple(f):k for k,f in enumerate(s.F.tolist())}; s.K=3**m
        s.SETS=np.stack([((s.F==p)<<np.arange(m)).sum(1) for p in range(3)]); s.MEM=(np.arange(2**m)[:,None]>>np.arange(m))&1
    def tab(s,g,h,shift):
        a=[10*i for i in range(s.m)]; b,c=10*g-5,10*h-5+shift
        x=np.array([[alternate(b,a[i],c,a[j]) and i!=j for j in range(s.m)] for i in range(s.m)],dtype=np.int64); return s.MEM@x@s.MEM.T
    def C(s,g,h,rows=None,cols=None):
        r=slice(None) if rows is None else rows; c=slice(None) if cols is None else cols
        def tot(t): return sum(t[s.SETS[p][r]][:,s.SETS[p][c]] for p in range(3))
        return tot(s.tab(g,h,0)) if g!=h else np.minimum(tot(s.tab(g,g,1)),tot(s.tab(g,g,-1)))
if __name__=="__main__":
    for m in (5,7):
        T=Typen(m); S,W,mu=SOL[m]; S=[(g,T.NR[tuple(map(int,f))],w) for g,f,w in S]
        w=np.array([x[2] for x in S]); CS=np.array([[T.C(g,h,[a],[b])[0,0] if g<=h else T.C(h,g,[b],[a])[0,0] for h,b,_ in S] for g,a,_ in S])
        print("m",m,"W",w.sum(),W,"Cw",CS@w,"diag",np.diag(CS)); print(CS, "Eigenwerte",np.round(np.linalg.eigvalsh(CS),3))
        # (C w)_y fuer alle Typen
        val=np.zeros((m,T.K),dtype=np.int64)
        for g in range(m):
            for (h,b,wt) in S:
                col=T.C(g,h,None,[b])[:,0] if g<=h else T.C(h,g,[b],None)[0]
                val[g]+=wt*col
        v=np.sort(val.ravel()); inS=[(g,a) for g,a,_ in S]
        print("kleinste Werte (Cw)_y:",v[:14],"mu",mu)
        eq=[(g,"".join(map(str,T.F[a]))) for g,a in np.argwhere(val<=mu)]; print("Typen mit (Cw)_y<=mu:",len(eq),eq)
