"""Tafeln fuer die Ungleichung einer Seite mit Zeichnungen von K_{p,q} und mehreren Typen (pr,qr;pf,qf): pr a- und qr b-Ecken als Wurzeln, je Flagge pf a- und qf b-Ecken (hoechstens je eine), pr+2pf=p, qr+2qf=q.
Aufruf: python3 tafeln.py p q aus.bin "[(2,2,1,1),(4,2,0,1),(2,4,1,0)]"     Kante a_i b_j hat die Nummer q*i+j."""
import sys,itertools,numpy as np
def cyc(x,y,z): return (x<y<z) or (y<z<x) or (z<x<y)
def crs(x,y,u,v): return cyc(x,u,y)!=cyc(x,v,y)
def halsketten(a,b):
    T=set()
    for c in itertools.combinations(range(a+b),a):
        w=tuple(0 if i in c else 1 for i in range(a+b)); T.add(min(w[i:]+w[:i] for i in range(a+b)))
    return sorted(T)
class Typ:
    def __init__(s,p,q,pr,qr,pf,qf):
        assert pr+2*pf==p and qr+2*qf==q and pf<=1 and qf<=1; s.pr,s.qr,s.pf,s.qf=pr,qr,pf,qf; s.n0=pr+qr; s.nr=pr*qr; s.nu=pf*qr+pr*qf+pf*qf; s.nG=s.n0*(s.n0+1) if pf and qf else s.n0; s.NZ=s.nG<<s.nu; s.T=halsketten(pr,qr)
    def benennungen(s,pa,pb):
        pts=sorted([(x,0,i) for i,x in enumerate(pa)]+[(x,1,j) for j,x in enumerate(pb)]); out=[]
        for h in range(s.n0):
            o=pts[h:]+pts[:h]; w=tuple(c for _,c,_ in o)
            if w in s.T: out.append((s.T.index(w),[i for _,c,i in o if c==0],[j for _,c,j in o if c==1]))
        return out
    def ring(s,t,pa,pb): A,B=iter(pa),iter(pb); return [next(A) if c==0 else next(B) for c in s.T[t]]
    def luecke(s,ro,x):
        for g in range(s.n0):
            if s.n0==1 or cyc(ro[g],x,ro[(g+1)%s.n0]): return g
            if s.n0==2 and ((ro[g]<x<ro[1-g]) if ro[g]<ro[1-g] else (x>ro[g] or x<ro[1-g])): return g
        raise ValueError
    def flagge(s,ro,x,y):
        if x is None: return s.luecke(ro,y)
        if y is None: return s.luecke(ro,x)
        g,h=s.luecke(ro,x),s.luecke(ro,y); return 2*g+(0 if cyc(ro[g],x,y) else 1) if g==h else 2*s.n0+(s.n0-1)*g+(h if h<g else h-1)
    def orte(s,ro,G,schritt=100):
        if s.pf and s.qf:
            if G<2*s.n0: g=G//2; return (ro[g]+30,ro[g]+60) if G%2==0 else (ro[g]+60,ro[g]+30)
            g,h=divmod(G-2*s.n0,s.n0-1); h+=h>=g; return ro[g]+30,ro[h]+30
        return (ro[G]+30,None) if s.pf else (None,ro[G]+30)
    def spiegel(s):
        out=[]
        for t,c in enumerate(s.T):
            ro=[100*(i+1) for i in range(s.n0)]; M=100*(s.n0+1); pa=[ro[i] for i in range(s.n0) if c[i]==0]; pb=[ro[i] for i in range(s.n0) if c[i]==1]; m=lambda x:None if x is None else (M-x)%M
            for t2,I,J in s.benennungen([m(x) for x in pa],[m(x) for x in pb]):
                rb=[0]*s.nr
                for i in range(s.pr):
                    for j in range(s.qr): rb[I[i]*s.qr+J[j]]=i*s.qr+j
                rm=np.array([sum(((r>>b)&1)<<rb[b] for b in range(s.nr)) for r in range(1<<s.nr)]); zm=np.zeros(s.NZ,np.int64); ro2=s.ring(t2,[m(pa[i]) for i in I],[m(pb[j]) for j in J])
                ub=[0]*s.nu; z=0
                if s.pf:
                    for j in range(s.qr): ub[J[j]]=j
                    z=s.qr
                if s.qf:
                    for i in range(s.pr): ub[z+I[i]]=z+i
                if s.pf and s.qf: ub[s.nu-1]=s.nu-1
                um=np.array([sum(((u>>b)&1)<<ub[b] for b in range(s.nu)) for u in range(1<<s.nu)])
                for G in range(s.nG):
                    x,y=s.orte(ro,G); assert s.flagge(ro,x,y)==G; G2=s.flagge(ro2,m(x),m(y)); zm[(G<<s.nu)+np.arange(1<<s.nu)]=um+(G2<<s.nu)
                if t2!=t or ((rm[rm]==np.arange(1<<s.nr)).all() and (zm[zm]==np.arange(s.NZ)).all()): out.append((t2,rm,zm)); break
            else: raise ValueError('keine Involution')
        # fuer t2!=t muss die Rueckabbildung die Umkehrung sein
        for t,(t2,rm,zm) in enumerate(out):
            if t2>t: r=np.zeros_like(rm); r[rm]=np.arange(len(rm)); z=np.zeros_like(zm); z[zm]=np.arange(len(zm)); out[t2]=(t,r,z)
        return out
    def namen(s,p,q,w):
        n=p+q; xa=[i for i in range(n) if w[i]==0]; xb=[i for i in range(n) if w[i]==1]; cod=lambda i,j:q*i+j; out=[]
        for IA in itertools.combinations(range(p),s.pr):
            for JB in itertools.combinations(range(q),s.qr):
                RA=[i for i in range(p) if i not in IA]; RB=[j for j in range(q) if j not in JB]
                if s.pf and s.qf: P=(((RA[0],RB[0]),(RA[1],RB[1])),((RA[0],RB[1]),(RA[1],RB[0])))
                elif s.pf: P=(((RA[0],None),(RA[1],None)),)
                else: P=(((None,RB[0]),(None,RB[1])),)
                for t,I,J in s.benennungen([xa[i] for i in IA],[xb[j] for j in JB]):
                    I=[IA[i] for i in I]; J=[JB[j] for j in J]; ro=s.ring(t,[xa[i] for i in I],[xb[j] for j in J])
                    fl=lambda x,y:([cod(x,j) for j in J] if x is not None else [])+([cod(i,y) for i in I] if y is not None else [])+([cod(x,y)] if x is not None and y is not None else [])
                    o=lambda x,y:(None if x is None else xa[x],None if y is None else xb[y])
                    for f1,f2 in P: out.append((t,s.flagge(ro,*o(*f1)),s.flagge(ro,*o(*f2)),fl(*f1),fl(*f2),[cod(i,j) for i in I for j in J]))
        return out
def woerter(p,q):
    W=set(); n=p+q
    for c in itertools.combinations(range(n),p):
        w=tuple(0 if i in c else 1 for i in range(n)); W.add(min(min(v[i:]+v[:i] for i in range(n)) for v in (w,w[::-1])))
    return sorted(W)
def paare(p,q,w):
    n=p+q; xa=[i for i in range(n) if w[i]==0]; xb=[i for i in range(n) if w[i]==1]; return [(q*i+j,q*i2+j2) for i in range(p) for i2 in range(i+1,p) for j in range(q) for j2 in range(q) if j!=j2 and crs(xa[i],xb[j],xa[i2],xb[j2])]
def aut(p,q,w):
    n=p+q; out=set(); xa=[i for i in range(n) if w[i]==0]; xb=[i for i in range(n) if w[i]==1]
    for re in (0,1):
        for h in range(n):
            f=lambda x:((-x if re else x)+h)%n
            if all(w[f(x)]==w[x] for x in range(n)): out.add(tuple(q*xa.index(f(xa[i]))+xb.index(f(xb[j])) for i in range(p) for j in range(q)))
    return sorted(out)
if __name__=="__main__":
    p,q=int(sys.argv[1]),int(sys.argv[2]); TY=[Typ(p,q,*t) for t in eval(sys.argv[4])]; WO=woerter(p,q); A=[p,q,p*q,len(TY),len(WO)]
    for y in TY:
        A+=[y.nr,y.nu,y.nG,len(y.T)]
        for t2,rm,zm in y.spiegel(): A+=[t2]+[int(x) for x in rm]+[int(x) for x in zm]
    for w in WO:
        for y in TY:
            N=y.namen(p,q,w); A+=[len(N)]
            for t,G1,G2,u,v,r in N: A+=[t,G1,G2]+u+v+r
        P=paare(p,q,w); U=aut(p,q,w); A+=[len(P)]+[x for e in P for x in e]+[len(U)]+[x for e in U for x in e]
        orb=[min(e[i] for e in U) for i in range(p*q)]; ids={o:i for i,o in enumerate(sorted(set(orb)))}; A+=[len(ids)]+[ids[o] for o in orb]
    np.array(A,np.int32).tofile(sys.argv[3]); print('Woerter',len(WO),'Muster je Typ',[(len(y.T)<<y.nr,y.NZ) for y in TY],'Terme je Wort',[[len(y.namen(p,q,w)) for y in TY] for w in WO][:3])
