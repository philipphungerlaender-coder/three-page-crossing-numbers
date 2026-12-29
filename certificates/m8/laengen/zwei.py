"""Zwei Ebenen: Baum von Faellen fuer eine kleine Teilliste (Typen mit Masse), dann jedes Blatt auf die ganze Liste erweitern; verletzte Typen kommen in die Teilliste"""
from basis import *
from loeser import Loeser
import baum
class Klein(baum.Baum):
    """Baum fuer die Teilliste; merkt sich in jedem Blatt den Zustand des Loesers"""
    def runden(s,q,i): return dict(art="blatt",i=i,co=q.p,zu=q.zustand(),mi=q.mi)
def natuerlich(A,C,D,sub):
    """Fortsetzung einer Menge von der Teilliste auf die ganze Liste: Abstand, {s: C(r,s) >= t} oder {s im Abstand e: C(r,s) <= t}, auch Komplemente"""
    A=np.asarray(A,bool)
    for e in range(8):
        g=D==e
        if (g[sub]==A).all(): return g,("d",e)
    for r in sub:
        for t in range(1,10):
            g=C[r]>=t; g[r]=True
            if (g[sub]==A).all(): return g,("b",int(r),t)
    for r in sub:
        for t in range(0,10):
            g=(D==D[r])&(C[r]<=t)
            if (g[sub]==A).all(): return g,("c",int(r),t)
            g=(D==D[r])&~(C[r]<=t)
            if (g[sub]==A).all(): return g,("cn",int(r),t)
    return None,None
def auswahl(q,anz,v):
    X,x=q.moment(); F,h,Sl=q.teile(q.U,q.u0,q.g,q.p,v); o=np.argsort(-x); a=set(o[:anz//2][x[o[:anz//2]]>1e-7].tolist())
    top=o[:60]; m2=np.partition(Sl[:,top],8,axis=1)[:,:8].mean(1); a|=set(np.argsort(m2)[:anz-len(a)].tolist()); return np.array(sorted(a))
def fort(zu,sub,C,pr):
    """Zustand der Teilliste auf die ganze Liste fortsetzen: neue Typen wie der aehnlichste Typ mit denselben Bedingungen"""
    N=len(C); alt=np.zeros(N,bool); alt[sub]=True; wie=np.empty(N,int); wie[sub]=np.arange(len(sub)); D=C[:,sub].astype(np.float32); nn=(D[sub]**2).sum(1); P=np.stack([a for a,_ in pr],1) if pr else np.zeros((N,0)); neu=np.flatnonzero(~alt)
    for i in range(0,len(neu),500):
        s=neu[i:i+500]; d=nn[None]+(D[s]**2).sum(1)[:,None]-2*D[s]@D[sub].T
        if P.shape[1]: d=d+1e4*(P[s][:,None]!=P[sub][None]).sum(2)
        wie[s]=d.argmin(1)
    z=dict(U=zu["U"][wie],u0=zu["u0"],g=zu["g"],p=zu["p"],k=zu["k"],A=zu["A"][:,wie],mu=zu["mu"][wie],qs=zu["qs"][wie],I=sub[zu["I"]].astype(np.int32),J=sub[zu["J"]].astype(np.int32),b=zu["b"],Gk=zu["Gk"]); return z
def lade(q,z):
    for a,b in z.items(): setattr(q,a,b.copy())
    q.c=q.C[q.I,q.J].copy()
def wege(k,pr,sub,fest=()):
    """Blaetter mit ihren Bedingungen (Mengen der Teilliste, mindestens k) und ausgeschlossenen Mengen"""
    if k["art"]=="blatt": yield k,pr,fest; return
    A=np.asarray(k["A"],bool); n1=k["n1"]; kk=k["k"]
    if kk==0: yield from wege(k["null"],pr,sub,fest+(A,))
    else: yield from wege(k["null"],pr+((A,"hoechstens",kk),),sub,fest)
    yield from wege(k["eins"],pr+((A,"mindestens",kk+1),),sub,fest)
def merke_n(k,n1):
    if k["art"]=="knoten": k["n1"]=n1; merke_n(k["null"],n1); merke_n(k["eins"],n1)
def rest(zu,i,N):
    """Zustand der ganzen Liste auf die Teilliste i einschraenken"""
    neu=np.full(N,-1); neu[i]=np.arange(len(i)); g=(neu[zu["I"]]>=0)&(neu[zu["J"]]>=0); z={a:(b[i] if a in ("U","qs","mu") else b[:,i] if a=="A" else b) for a,b in zu.items()}
    for a in ("I","J"): z[a]=neu[zu[a][g]].astype(np.int32)
    for a in ("b","Gk"): z[a]=zu[a][g]
    return z
def blatt(C,C0,n,B,prv,sub,zu,laut=True,runden=8,zk=40,zg=25,ziel=0.01,hoch=0.03):
    """erweitert die Loesung der Teilliste auf die ganze Liste; nimmt Typen mit Masse und verletzte Typen dazu"""
    N=len(C); t0=time.time(); D=C.astype(np.float32)
    for ru in range(runden+4):
        t1=time.time(); qs=Loeser(C[np.ix_(sub,sub)],C0[sub],np.zeros(len(sub)),0.0,n,pr=[(a[sub],k) for a,k in prv],r=zu["U"].shape[1],kap=0.7); lade(qs,zu)
        ok=qs.lauf(B+hoch,rand=3e-4,zeit=zk,gut=1e-4,gutmin=8e-5,neu_=4,cutab=2,maxcut=40,warm=True); tk=time.time()-t1
        if not ok: 
            if laut: print("      klein %d Typen NEIN %.5f %.0f s"%(len(sub),qs.mi,tk),flush=True)
            return False,None,sub,qs
        q=Loeser(C,C0,np.zeros(N),0.0,n,pr=prv,r=zu["U"].shape[1],kap=0.7); lade(q,fort(qs.zustand(),sub,C,prv)); t2=time.time()
        ok=q.lauf(B+ziel,rand=3e-4,zeit=zg*(1+0.5*ru),gut=1e-4,gutmin=8e-5,neu_=4,cutab=10**9,maxcut=99,warm=True)
        if laut: print("      klein %d Typen ok %.0f s, %d Schnitte; gross %s %.5f %.0f s"%(len(sub),tk,(qs.p**2>1e-7).sum(),ok,q.mi,time.time()-t2),flush=True)
        if ok: return True,q,sub,qs
        if ru+1>=runden and q.mi<-2e-3 or ru>=runden+3: return False,q,sub,qs
        st=q.letzt if hasattr(q,"letzt") else q.zustand(); q2=Loeser(C,C0,np.zeros(N),0.0,n,pr=prv,r=zu["U"].shape[1],kap=0.7); lade(q2,st); X,x=q2.moment(); F,h,Sl=q2.teile(q2.U,q2.u0,q2.g,q2.p,B+ziel); drin=np.zeros(N,bool); drin[sub]=True
        k1=[i for i in np.argsort(-x) if not drin[i] and x[i]>1e-6][:120]; k2=[i for i in np.argsort(Sl.min(1)) if not drin[i] and Sl[i].min()<-5e-4][:80]; neu=sorted(set(k1)|set(k2))
        if not neu: neu=[i for i in np.argsort(Sl.min(1)) if not drin[i]][:60]
        sub=np.union1d(sub,neu); zu=rest(st,sub,N)
    return False,q,sub,qs
alt_mengen=baum.mengen
def nur_k(C,d,X,x,B): return [z for z in alt_mengen(C,d,X,x,B) if z[5]>=1]
baum.mengen=nur_k
def baue(k,pr,fn):
    if k["art"]=="blatt": e=fn(k,pr); return e
    A=np.asarray(k["A"],bool); a=baue(k["null"],pr+((A,"hoechstens",k["k"]),),fn)
    if a is None: return None
    b=baue(k["eins"],pr+((A,"mindestens",k["k"]+1),),fn)
    return None if b is None else (A,k["k"],a,b)
def loese(L,r,n,B,anz=int(os.environ.get('ANZ','500'))):
    C=cm(L,L); C0=cm([r],L)[0]; D=L//n3; N=len(L); t0=time.time(); F=max(0.4,(N/3000)**1.7); q=Loeser(C,C0,np.zeros(N),0.0,n,r=min(16,N),kap=0.7); warm=False
    for v in (B-2.5,B-1.5): ok=q.lauf(v,rand=3e-4,zeit=50*F,gut=1e-4,gutmin=8e-5,neu_=4,cutab=10**9,maxcut=24,warm=warm); warm=True
    sub=auswahl(q,min(anz,N),B-1.5); print(wort(r),N,"Typen, Auswahl",len(sub),"%.0f s"%(time.time()-t0),flush=True)
    for versuch in range(6):
        k=Klein(C[np.ix_(sub,sub)].astype(np.int64),C0[sub].astype(np.int64),np.zeros(len(sub),np.int64),0.0,n,B+float(os.environ.get('HOCH','0.1')),B,0,D[sub]).knoten(np.arange(len(sub)),[],None,0,"")
        if k["art"]=="offen": print("   klein offen",flush=True); return None
        merke_n(k,n-1); neu=[sub]; blaetter=[]; mengen={}
        def fn(bl,pr):
            prv=[]; bed=[]
            for A,art,kk in pr:
                key=A.tobytes()
                if key not in mengen:
                    g,nam=natuerlich(A,C,D,sub); assert g is not None; mengen[key]=(g,nam)
                g,nam=mengen[key]; prv.append((g.astype(float),kk) if art=="mindestens" else ((~g).astype(float),n-1-kk)); bed.append((nam,art,kk))
            t1=time.time(); ok,q,s2,qs=blatt(C,C0,n,B,prv,sub,bl["zu"],runden=3,hoch=max(0.05,0.6*float(os.environ.get('HOCH','0.1')))); neu.append(s2); print("   Blatt",bed,"ok" if ok else "OFFEN","%d Schnitte, %.0f s"%((q.p**2>1e-7).sum() if q is not None else -1,time.time()-t1),flush=True)
            if not ok: return None
            ja=q.p**2>1e-7; blaetter.append(dict(L=L,z=(q.U.copy(),q.u0[None].copy()),mi=float(q.mi),A=q.A[ja].copy(),k=q.k[ja].copy(),nu=(q.p[ja]**2).copy(),pr=[(a.astype(np.int64),(q.mu[:,j]**2).copy(),int(kk)) for j,(a,kk) in enumerate(prv)])); return len(blaetter)-1
        T=baue(k,(),fn)
        if T is not None:
            def um(T): return T if isinstance(T,int) else (mengen[T[0].tobytes()][0],T[1],um(T[2]),um(T[3]))
            print("   geloest, %d Faelle, %.0f s"%(len(blaetter),time.time()-t0),flush=True); return dict(L=L,wurzel=r,ok=True,baum=um(T),blaetter=blaetter)
        s=sub
        for x in neu: s=np.union1d(s,x)
        if len(s)==len(sub): print("   keine neuen Typen",flush=True); return None
        sub=s; print("   neuer Versuch mit %d Typen"%len(sub),flush=True)
    return None
