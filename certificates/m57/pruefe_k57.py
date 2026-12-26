"""Prueft ohne Lean alle endlichen Aussagen, auf denen K5.core_large und K7.core_large beruhen, in ganzen Zahlen.
Aufruf: python3 pruefe_k57.py <Lean-Projekt>/BookCrossing
Gelesen werden K5/Core.lean, K7/Core.lean, Data1.lean und Data2*.lean; die Kreuzungszahlen werden aus der Definition berechnet."""
import re, sys, time, itertools
import numpy as np
D0=sys.argv[1] if len(sys.argv)>1 else "BookCrossing"
def lies(p): return open(f"{D0}/{p}",encoding="utf-8").read()
def felder(x,w,k): return [(x>>(w*i))&((1<<w)-1) for i in range(k)]
def zwischen(x,y,u,v): return (min(x,y)<u<max(x,y))!=(min(x,y)<v<max(x,y))
class Fall:
    def __init__(s,m):
        s.m=m; s.F=list(itertools.product(range(3),repeat=m)); s.T=[(g,f) for g in range(m) for f in s.F]; s.nr={t:i for i,t in enumerate(s.T)}
        s.SETS=np.array([[sum(1<<i for i in range(m) if f[i]==q) for f in s.F] for q in range(3)]); mem=(np.arange(2**m)[:,None]>>np.arange(m))&1; s.tab={}
        # Kreuzungen zweier Kantenmengen (Teilmengen der a-Knoten) an b-Knoten in den Luecken g und h, b-Knoten in dieser Reihenfolge
        for g in range(m):
            for h in range(m):
                b,c=10*g-5,10*h-5+(1 if g==h else 0)
                x=np.array([[i!=j and zwischen(b,10*i,c,10*j) for j in range(m)] for i in range(m)],dtype=np.int64); s.tab[g,h]=mem@x@mem.T
    def zeile(s,t):
        """C_{t,y} fuer alle Typen y"""
        g,f=t; S=[sum(1<<i for i in range(s.m) if f[i]==q) for q in range(3)]; out=[]
        for h in range(s.m):
            if h!=g: out.append(sum(s.tab[g,h][S[q]][s.SETS[q]] for q in range(3)))
            else: out.append(np.minimum(sum(s.tab[g,g][S[q]][s.SETS[q]] for q in range(3)),sum(s.tab[g,g][:,S[q]][s.SETS[q]] for q in range(3))))
        return np.concatenate(out)
    def C(s,x,y): return int(s.zeile(x)[s.nr[y]])
    def werte(s,t):
        """t[q][g][Menge] -> Werte je Seite an allen Typen"""
        return [np.array([z for g in range(s.m) for z in np.array(t[q][g],dtype=object)[s.SETS[q]]],dtype=object) for q in range(3)]
def fns(text,name,m):
    out=[]
    for line in re.search(r"def "+name+r" : List Fn := \[\n?(.*?)\]\n(?=def|end|/--)",text,re.S).group(1).split("\n"):
        if not line.strip(): continue
        e,v=map(int,re.match(r"\s*⟨(\d+), (\d+), fun",line).groups()); nums=[int(x,16) for x in re.findall(r"0x[0-9a-f]+",line)]; pg=len(nums)==m; assert pg or len(nums)==3*m
        assert not pg or "fun _ g" in line
        out.append((e,v,[[felder(nums[g] if pg else nums[q*m+g],v+1,2**m) for g in range(m)] for q in range(3)]))
    return out
def typ(txt): 
    z=list(map(int,txt.split())); return (z[0],tuple(z[1:]))
def block(core,name): return re.search(r"def "+name+r" : [^\n]*? := (\[.*?\])\n(?=/--|def|\n)",core,re.S).group(1)
def pruefe(m,NUM,DEN,tau):
    t0=time.time(); A=Fall(m); T=A.T; n=len(T); core=lies(f"K{m}/Core.lean"); d1=lies(f"K{m}/Data1.lean"); d2=lies(f"K{m}/Data2.lean")
    self_=np.array([sum(f.count(q)*(f.count(q)-1)//2 for q in range(3)) for g,f in T],dtype=object); code=[sum(f[i]*3**i for i in range(m)) for g,f in T]
    # Gruppe der Ordnung 12m, Bahn von tau
    def bild(t,flip,r,p):
        g,f=t; f=list(f)
        if flip: f=f[::-1]; g=(m-g)%m
        f=f[-r:]+f[:-r] if r else f; return ((g+r)%m,tuple(p[x] for x in f))
    G=[(flip,r,p) for flip in (0,1) for r in range(m) for p in itertools.permutations(range(3))]; B={bild(tau,*x) for x in G}
    assert len(G)==12*m==len(B)
    O=[int(x,16) for x in re.findall(r"0x[0-9a-f]+",re.search(r"def O%d : Nat → Nat := (.*)"%m,d1).group(1))]
    inO=np.array([bool((O[g]>>c)&1) for (g,f),c in zip(T,code)]); assert {t for t,b in zip(T,inO) if b}==B
    # Fall 1: Abstand jedes Typs ausserhalb der Bahn zu sich selbst
    M,lam=map(int,re.search(r"def C1 : Cert := ⟨%d, \d+, (\d+), (\d+), Lt1, Ls1⟩"%m,d1).groups()); assert M*NUM==lam*DEN
    P=np.zeros(n,dtype=object)
    for e,v,t in fns(d1,"Lt1",m): a=A.werte(t); P+=e*(a[0]+a[1]+a[2]-3*2**v)**2
    for e,v,t in fns(d1,"Ls1",m): a=A.werte(t); P+=e*((a[0]-a[1])**2+(a[0]-a[2])**2+(a[1]-a[2])**2)
    sl=M*self_-lam-P; k=min(sl[~inO]); assert k>=1
    print(f"m = {m}: Fall 1, kleinster Abstand auf der Diagonalen ausserhalb der Bahn ({n-len(B)} Typen): {k} = {k/M:.5f} M")
    # Fall 2
    M,lam=map(int,re.search(r"def C2 : Cert := ⟨%d, \d+, (\d+), (\d+), Lt2, \[\]⟩"%m,d2).groups()); assert M*NUM!=lam*DEN
    w,nums,kap,a_,l_,u0,ct=re.search(r"def S2 : (?:Side|Wide) := ⟨(\d+), fun g => \[(.*?)\]\.getD g 0, (\d+), (\d+), (\d+), (\d+), (\d+)",d2,re.S).groups(); w,kap,u0=int(w),int(kap),int(u0); assert (int(a_),int(l_))==(DEN,NUM)
    b=w+(8 if m==5 else 10); nums=[int(x,16) for x in nums.split(", ")]; U=np.array([((nums[g]>>(b*c))&(2**w-1))-u0 for (g,f),c in zip(T,code)],dtype=object); Ct=A.zeile(tau).astype(object); V=DEN*Ct-NUM; assert M==kap*DEN*2*u0
    W=[]
    for part in re.findall(r"Lt2_\d+",re.search(r"def Lt2 : List Fn := (.*)",d2).group(1)):
        for e,v,t in fns(lies(f"K{m}/{part.replace('Lt2_','Data2_')}.lean"),part,m): a=A.werte(t); W.append((e,a[0]+a[1]+a[2]-3*2**v))
    ok=2*Ct<=self_+self_[A.nr[tau]]; ok=ok.astype(bool)
    def delta(i,J):
        """Abstand des Typs i zu den Typen J (ganze Zahlen)"""
        C=A.zeile(T[i]).astype(object)[J]; return kap*(2*u0*(DEN*C-NUM)+V[i]*U[J]+U[i]*V[J])-sum(e*x[i]*x[J] for e,x in W)
    J=np.nonzero(ok)[0]; dg=kap*(2*u0*(DEN*self_[J]-NUM)+2*U[J]*V[J])-sum(e*x[J]*x[J] for e,x in W)
    S6=[typ(x) for x in re.findall(r"mk ([\d ]+)",block(core,"S6"))]; amb=[(typ(a),list(map(int,v.split(", ")))) for a,v in re.findall(r"\(mk ([\d ]+), \[([-\d, ]+)\]\)",block(core,"amb"))]
    r=len(re.findall(r"^def uq\d",core,re.M)); uq=[[typ(x) for x in re.findall(r"mk ([\d ]+)",block(core,f"uq{q}"))] for q in range(r)]
    near=[{typ(a):typ(c) for a,c in re.findall(r"\(mk ([\d ]+), mk ([\d ]+)\)",block(core,f"near{q}"))} for q in range(r)]
    spez={a for a,_ in amb}|{x for u in uq for x in u}; null={T[j] for j,x in zip(J,dg) if x==0}; assert null==spez and min(dg)==0
    k=min(x for x in dg if x>0); print(f"  Fall 2: {len(J)} Typen vertraeglich mit tau, Abstand 0 zu sich selbst bei genau {len(null)} (Vereinigung der {r} Bilder der Loesung, die tau enthalten), sonst mindestens {k} = {k/M:.2e} M")
    # Bilder der Loesung, die tau enthalten
    bl={frozenset(bild(t,*x) for t in S6) for x in G}; bl=[b for b in bl if tau in b]; assert len(bl)==r and set().union(*bl)==spez
    assert {t for t in spez if sum(t in b for b in bl)>1}=={a for a,_ in amb} and sorted(map(sorted,uq))==sorted(sorted(t for t in b if sum(t in c for c in bl)==1) for b in bl)
    assert all(any(set(uq[q])<=b<=set(near[q]) for b in bl) for q in range(r))
    for q in range(r):
        for s in uq[q]:
            i=A.nr[s]; K=J[(2*A.zeile(s).astype(object)[J]<=self_[J]+self_[i]).astype(bool)]; d=delta(i,K); assert min(d)==0; assert {T[j] for j,x in zip(K,d) if x==0}==set(near[q])
        Y=list(near[q]); C=np.array([[A.C(x,y) for y in Y] for x in Y]); Cp=np.array([[A.C(near[q][x],near[q][y]) for y in Y] for x in Y]); assert set(near[q].values())<=set(S6) and (Cp<=C).all()
    print(f"  {sum(map(len,uq))} eindeutige Typen in {r} Loesungen, je {len(near[0])} Typen mit Abstand 0 (genau die Tabelle), Ersetzen erhoeht keine Kreuzungszahl")
    c0,mu,ds=re.search(r"okF amb (\d+) (\d+) \[([\d, ]+)\]",core).groups(); c0,mu=int(c0),int(mu); ds=list(map(int,ds.split(", ")))
    for x,vx in amb:
        for y,vy in amb: assert mu+sum(d*a*b for d,a,b in zip(ds,vx,vy))<=c0*A.C(x,y)
    assert 100*c0*NUM<81*DEN*mu; print(f"  {len(amb)} mehrdeutige Typen, dort C - {mu//c0} positiv semidefinit")
    sol=[(typ(a),int(x)) for a,x in re.findall(r"\(mk ([\d ]+), (\d+)\)",block(core,"sol6"))]; assert [t for t,_ in sol]==S6 and sum(x for _,x in sol)==DEN and all(sum(x*A.C(s,t) for t,x in sol)==NUM for s in S6)
    print(f"  Loesung: Gewichte {[x for _,x in sol]}, Summe {DEN}, jede Zeile {NUM}. Zeit {time.time()-t0:.1f} s")
pruefe(5,71,114,(0,(0,0,1,1,2)))
pruefe(7,1581,982,(2,(2,0,0,1,1,1,2)))
print("alles bestaetigt")
