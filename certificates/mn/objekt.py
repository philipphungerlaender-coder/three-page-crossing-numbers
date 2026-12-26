"""Grenzobjekt der KPS-Zeichnung (k=3): Kreis A0 B0 A1 B1 A2 B2 (Gruppen 0..5), Seite von A_i-B_j = (i+j)%3.
Liefert (1) die Konfigurationen mit positiver Dichte, (2) je Typ die Vektoren, auf denen Q verschwinden muss."""
import itertools,pickle,numpy as np,collections
K=3
def seite(ga,gb): return ((ga//2)+(gb//2))%3       # ga gerade (A), gb ungerade (B), schon mod 6
def normcode(M,k=3):
    mp={};c=0
    for z in M:
        for d in z: mp.setdefault(d,len(mp)); c=c*k+mp[d]
    return c
class Konf:
    def __init__(s,B):
        s.konf=B['konf']; s.off=B['off']; s.tab={}
        for q,(w,pa,pb,D) in enumerate(s.konf):
            p,r,N=D.shape; code=np.zeros(N,np.int64)
            for a in range(p):
                for b in range(r): code=code*3+D[a,b]
            s.tab[w]=(q,{int(c):i for i,c in enumerate(code)})
    def index(s,seq,page):
        """seq: Liste (typ, name) in Kreisreihenfolge, page(a,b) Seite; Nummer der Konfiguration"""
        n=len(seq); best=None
        for re in (0,1):
            for sh in range(n):
                q=[seq[(sh-i)%n] if re else seq[(sh+i)%n] for i in range(n)]; w=tuple(x[0] for x in q)
                if w not in s.tab: continue
                A=[x[1] for x in q if x[0]==0]; Bb=[x[1] for x in q if x[0]==1]; c=normcode([[page(a,b) for b in Bb] for a in A])
                if best is None or c<best[1]: best=(w,c)
        qn,t=s.tab[best[0]]; return s.off[qn]+t[best[1]]
def dichte(KF,p,r,spiegel=False):
    """Dichten der Konfigurationen im Grenzobjekt"""
    d=collections.Counter(); 
    for ga in itertools.combinations_with_replacement((0,2,4),p):
        for gb in itertools.combinations_with_replacement((1,3,5),r):
            # Gewicht: Multinomial
            from math import factorial as F
            wa=F(p); wb=F(r)
            for g in (0,2,4): wa//=F(ga.count(g))
            for g in (1,3,5): wb//=F(gb.count(g))
            seq=sorted([(g,0,i) for i,g in enumerate(ga)]+[(g,1,i) for i,g in enumerate(gb)]); pg=lambda a,b:seite(ga[a],gb[b])
            d[int(KF.index([(t,i) for g,t,i in seq],pg))]+=wa*wb
    ges=sum(d.values()); return {k:v/ges for k,v in d.items()}
def kernvektoren(typ,flaggen,t):
    """alle Vektoren (Indexlisten mit Vielfachheit) der Flaggendichten im Grenzobjekt fuer den Wurzeltyp"""
    wort,tc=typ; n=len(wort); p0,r0,p1,r1=t; ia=[i for i,x in enumerate(wort) if x==0]; ib=[i for i,x in enumerate(wort) if x==1]
    dig=[(tc//K**(p0*r0-1-i))%K for i in range(p0*r0)]; idx={f:i for i,f in enumerate(flaggen)}; out=set()
    for mir in (0,1):
        # gespiegeltes Objekt: Gruppenfolge rueckwaerts
        def sei(ua,ub):
            ga,gb=(ua%6,ub%6) if not mir else ((-ua)%6,(-ub)%6); return seite(ga,gb)
        par=0                                   # Gruppe gerade = A, auch gespiegelt
        def rek(l,us):
            if l==n: yield tuple(us); return
            lo=us[-1] if us else None
            if l==0: rng=range(0,6)
            else: rng=range(lo,us[0]+7)
            for u in rng:
                if (u%2)!=wort[l]: continue
                yield from rek(l+1,us+[u])
        for us in rek(0,[]):
            if n>1 and us[-1]==us[0]+6 and False: continue
            ro=[[sei(us[ia[a]],us[ib[b]]) for b in range(r0)] for a in range(p0)]
            # Farben: pi mit pi(ro)=dig
            mp={}; ok=True
            for a in range(p0):
                for b in range(r0):
                    d=dig[a*r0+b]; x=ro[a][b]
                    if mp.setdefault(x,d)!=d: ok=False
            if not ok or len(set(mp.values()))!=len(mp): continue
            frei=[x for x in range(3) if x not in mp]; ziel=[x for x in range(3) if x not in mp.values()]
            for per in itertools.permutations(ziel):
                pi=dict(mp); pi.update(zip(frei,per))
                def lagen(typb):
                    """je Gruppe (mod 6) dieses Buchstabens die moeglichen (Luecke 1..n, u)"""
                    L=collections.defaultdict(list); ue=list(us)+[us[0]+6]
                    for l in range(n):
                        for u in range(ue[l],ue[l+1]+1):
                            if u%2==typb: L[u%6].append((l+1,u))
                    return [L[g] for g in sorted(L)]
                La=lagen(0); Lb=lagen(1)
                if p1==0 and r1==1:
                    for wahl in itertools.product(*Lb):
                        v=[]
                        for g,u in wahl:
                            c=0
                            for a in range(p0): c=c*K+pi[sei(us[ia[a]],u)]
                            v.append(idx[(((g,1),),c)])
                        out.add(tuple(sorted(v)))
                elif p1==1 and r1==0:
                    for wahl in itertools.product(*La):
                        v=[]
                        for g,u in wahl:
                            c=0
                            for b in range(r0): c=c*K+pi[sei(u,us[ib[b]])]
                            v.append(idx[(((g,0),),c)])
                        out.add(tuple(sorted(v)))
                else:
                    for wa in itertools.product(*La):
                        for wb in itertools.product(*Lb):
                            v=[]
                            for ga,ua in wa:
                                for gb,ub in wb:
                                    alle=sorted([(ga,ua,0),(gb,ub,1)]); lg=tuple((x[0],x[2]) for x in alle); c=0
                                    for x in alle:
                                        if x[2]==0:
                                            for b in range(r0): c=c*K+pi[sei(ua,us[ib[b]])]
                                        else:
                                            for a in range(p0): c=c*K+pi[sei(us[ia[a]],ub)]
                                    c=c*K+pi[sei(ua,ub)]; v.append(idx[(lg,c)])
                            out.add(tuple(sorted(v)))
    return sorted(out)
def raum(vek,n):
    if not vek: return np.zeros((n,0)),np.eye(n)
    V=np.zeros((len(vek),n))
    for i,v in enumerate(vek):
        for x in v: V[i,x]+=1
    U,S,W=np.linalg.svd(V,full_matrices=True); r=int((S>1e-9*S[0]).sum()); return W[:r].T,W[r:].T
if __name__=="__main__":
    B=pickle.load(open('b34.pkl','rb')); KF=Konf(B); p=dichte(KF,3,4); print("Konfigurationen mit positiver Dichte:",len(p)); z=np.load('m34.npz'); c=z['c']
    print("Dichte der Kreuzungen",sum(v*c[k] for k,v in p.items()),1/9)
    import scipy.sparse as sps
    N=B['N']; tr=np.array(sorted(p)); w=np.array([p[k] for k in tr]); ip,ix,v=z['ip'],z['ix'],z['v']; q=np.zeros(len(z['tp'])-1)
    for k,wk in zip(tr,w): q[ix[ip[k]:ip[k+1]]]+=wk*v[ip[k]:ip[k+1]]
    aus=[]; mx=0
    for b in B['bl']:
        kv=kernvektoren(b['typ'],b['flaggen'],b['t']); U0,U1=raum(kv,b['n']); n=b['n']; I,J=np.triu_indices(n); X=np.zeros((n,n)); X[I,J]=q[b['off']:b['off']+b['L']]*np.where(I==J,1,1/np.sqrt(2)); X=X+X.T-np.diag(np.diag(X))
        e=np.linalg.eigvalsh(X); rk=int((e>1e-7).sum()); rest=np.abs(U1.T@X).max() if U1.shape[1] else 0; mx=max(mx,rest); aus.append((b['typ'],b['t'],n,len(kv),U0.shape[1],rk,rest,e.min()))
    print("groesster Rest von X ausserhalb des Kerns",mx)
    ct=collections.Counter((a[1],a[2],a[3],a[4],a[5]) for a in aus)
    for k,x in sorted(ct.items(),key=lambda t:str(t)): print(x,"mal: Typ",k[0],"Flaggen",k[1],"Vektoren",k[2],"Dimension",k[3],"Rang des Moments",k[4])
    pickle.dump(dict(tr=tr,w=w),open('kps34.pkl','wb'))
