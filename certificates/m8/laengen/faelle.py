"""Kette von Faellen fuer eine feste Wurzel: entweder kein Element in A (kleinere Liste, weiter) oder mindestens eines (Zertifikat mit Produktbedingung), dazu ganzzahlige Schnitte"""
from basis import *
from loeser import Loeser
import baum
def loes(C,C0,n,v,pr,zu,zeit,rang,seed=0,maxcut=24,laut=False,start=None):
    q=Loeser(C,C0,np.zeros(len(C)),0.0,n,pr=pr,r=min(rang,len(C)),kap=0.7,seed=seed); warm=False
    if zu is not None and zu["U"].shape[1]==q.r: q.lade(zu); warm=True
    elif start is not None: q.U,q.u0=start[0].copy(),start[1].copy()   # Loesung ohne Schnitte
    else:
        for vv in (v-0.7,v-0.2):
            q.lauf(vv,rand=3e-4,zeit=zeit*0.2,gut=1e-4,gutmin=8e-5,neu_=4,cutab=10**9,maxcut=maxcut,warm=warm); warm=True
    ok=q.lauf(v,rand=3e-4,zeit=zeit,gut=1e-4,gutmin=8e-5,neu_=4,cutab=2,maxcut=maxcut,warm=warm); return ok,q
def ergebnis(L,q,A=None):
    ja=q.p**2>1e-7; return dict(L=L,ok=True,z=(q.U.copy(),q.u0[None].copy()),mi=float(q.mi),A=q.A[ja].copy(),k=q.k[ja].copy(),nu=(q.p[ja]**2).copy(),pr=None if A is None else (A.astype(np.int64),(q.mu[:,0]**2).copy(),1))
def teil(zu,pos,i):
    """Zustand fuer die Teilliste i"""
    z2={a:(b[i] if a in ("U","qs","mu") else b[:,i] if a=="A" else b) for a,b in zu.items()}; neu=np.full(len(zu["U"]),-1); neu[i]=np.arange(len(i)); g=(neu[zu["I"]]>=0)&(neu[zu["J"]]>=0)
    for a in ("I","J"): z2[a]=neu[zu[a][g]].astype(np.int32)
    for a in ("b","Gk"): z2[a]=zu[a][g]
    return z2
def druecke(z,rang):
    """Loesung (U, u0) mit weniger Spalten"""
    U,u0=np.asarray(z[0],float),np.asarray(z[1],float).ravel(); w,Q=np.linalg.eigh(U.T@U); Q=Q[:,::-1][:,:rang]; return U@Q,u0@Q
def mit_faellen(L,r,n,B,rang=12,zeit=40,ziel=0.01,tiefe=0,zu=None,tmax=6,start=None):
    """Kette von Zertifikaten oder None"""
    F=max(1.0,(len(L)/1200)**1.5); C=cm(L,L); C0=cm([r],L)[0]; t0=time.time(); sp="   "+"  "*tiefe; ok,q=loes(C,C0,n,B+ziel,(),zu,zeit*F*(0.6 if start is not None and len(L)>1500 else 1),rang,start=None if start is None else druecke(start,rang))
    if ok: print(sp+"Blatt %d Typen %.5f, %d Schnitte %.0f s"%(len(L),q.mi,(q.p**2>1e-7).sum(),time.time()-t0),flush=True); return [ergebnis(L,q)]
    if tiefe>=tmax: print(sp+"zu tief",flush=True); return None
    st=q.letzt if hasattr(q,"letzt") else q.zustand(); q.lade(st); X,x=q.moment(); kand=[k for k in baum.mengen(C,L//n3,X,x,q.basis(x,0.15)) if k[5]==0][:6]; print(sp+"%d Typen %.5f nach %.0f s, Kandidaten %s"%(len(L),q.mi,time.time()-t0,[(k[1][0],int(k[2].sum()),k[3],k[4]) for k in kand[:4]]),flush=True)
    for _,art,a,p1,c,_ in kand[:4]:
        a=np.asarray(a,bool); t1=time.time(); ok,q=loes(C,C0,n,B+ziel,[(a.astype(float),1)],st,zeit*F,rang); print(sp+"mindestens eines in %d Typen (%s): %s %.5f, %d Schnitte %.0f s"%(a.sum(),art[0],ok,q.mi,(q.p**2>1e-7).sum(),time.time()-t1),flush=True)
        if not ok: continue
        i=np.flatnonzero(~a); rest=mit_faellen(L[i],r,n,B,rang,zeit,ziel,tiefe+1,teil(st,None,i),tmax)
        if rest is not None: return [ergebnis(L,q,a)]+rest
    return None
