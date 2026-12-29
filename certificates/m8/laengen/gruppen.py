"""gruppen.py n fc.pkl ziel.pkl [grenze rang]: Listen der Wurzeln zu Mengen zusammenfassen, solange es fuer die Menge ein Zertifikat gibt"""
from basis import *
def start_neu(L, z, L2, C2):
    """Startwerte fuer die Menge L2 aus der Loesung fuer L; neue Typen wie der aehnlichste alte Typ"""
    U,u0=z; p=np.minimum(np.searchsorted(L,L2),len(L)-1); alt=L[p]==L2; V=np.empty((len(L2),U.shape[1])); V[alt]=U[p[alt]]; neu=np.flatnonzero(~alt)
    if len(neu):
        a=np.flatnonzero(alt); sp=a[np.random.default_rng(0).permutation(len(a))[:400]]; D=C2[:,sp].astype(np.float32); A=D[a]; na=(A*A).sum(1)
        for i in range(0,len(neu),500): B=D[neu[i:i+500]]; d=na[None]+(B*B).sum(1)[:,None]-2*B@A.T; V[neu[i:i+500]]=V[a[d.argmin(1)]]
    return V,u0
def fein(L, n, z, mi, zeit=25, C0=None):
    """mehr Abstand, damit beim Runden wenige Bits genuegen"""
    C=cm(L,L).astype(np.uint8); best=(z,mi)
    for ra,gu,ze in ((1.0e-3,5e-4,zeit),(3.0e-3,1.5e-3,zeit*0.6)):
        ok,z2,m2=msolve(L,[n],z[0].shape[1],ziel=0.004,z=best[0],zeit=ze,laut=0,C=C,rand=ra,gut=gu,geduld=5,C0=C0)
        if m2[0]>best[1]: best=(z2,float(m2[0]))
        if not ok: break
    return best
def mit_wurzel(L, r, n, rang, zeit=60):
    C=cm(L,L).astype(np.uint8); C0=cm([r],L)[0].astype(float); t0=time.time()
    for rg in (rang,2*rang):
        z=None
        for zi in (-1.5,-0.5,0.01):
            ok,z,mi=msolve(L,[n],min(rg,len(L)),ziel=zi,z=z,zeit=zeit,laut=0,C=C,rand=2e-4,gut=8e-5 if zi>0 else 5e-5,geduld=5,C0=C0)
            if not ok: break
        if ok: break
    if ok: z,m1=fein(L,n,z,float(mi[0]),C0=C0); return True,z,m1,time.time()-t0
    return False,z,float(mi[0]),time.time()-t0
def mit_schnitten(L, r, n, B, rang=12, zeit=200, laut=False, ziel=0.01, seed=0, maxcut=24):
    """Liste mit fester Wurzel r und ganzzahligen Schnitten (z - k)(z - k - 1) >= 0, wenn die quadratische Schranke nicht reicht"""
    from loeser import Loeser
    C=cm(L,L); C0=cm([r],L)[0]; t0=time.time(); q=Loeser(C,C0,np.zeros(len(L)),0.0,n,r=rang,kap=0.7,seed=seed); warm=False
    for v in (B-0.7,B-0.2,B+ziel):
        ok=q.lauf(v,rand=3e-4,zeit=zeit*(0.25 if v<B else 1),gut=1e-4,gutmin=8e-5,neu_=4,cutab=10**9 if v<B else 2,maxcut=maxcut,warm=warm); warm=True
        if laut: print("   v - B = %.3f %s Schlupf %.5f, Schnitte %d, %.0f s"%(v-B,ok,q.mi,len(q.p),time.time()-t0),flush=True)
        if not ok: return False,None,float(q.mi),time.time()-t0
    ja=q.p**2>1e-7; return True,dict(z=(q.U.copy(),q.u0[None].copy()),A=q.A[ja].copy(),k=q.k[ja].copy(),nu=(q.p[ja]**2).copy()),float(q.mi),time.time()-t0
def test(L, n, rang, z=None, L0=None, zeit=60, ziel=0.01, laut=0):
    C=cm(L,L).astype(np.uint8); t0=time.time()
    if z is not None:
        z=start_neu(L0,z,L,C); ok,z,mi=msolve(L,[n],rang,ziel=ziel,z=z,zeit=zeit,laut=laut,C=C,rand=2e-4,gut=8e-5,geduld=4); return ok,z,float(mi[0]),time.time()-t0
    for zi in (-1.5,-0.5,ziel):
        ok,z,mi=msolve(L,[n],rang,ziel=zi,z=z,zeit=zeit,laut=laut,C=C,rand=2e-4,gut=8e-5 if zi>0 else 5e-5,geduld=4)
        if not ok: break
    return ok,z,float(mi[0]),time.time()-t0
def fasse(N, n, grenze, rang, ziel, Z, leb):
    rest=sorted(N,key=lambda i:-len(N[i])); aus=[]; t0=time.time()
    while rest:
        i0=rest[0]; M=np.zeros(NT,bool); M[N[i0]]=True; L=np.flatnonzero(M); rg=min(rang,max(4,len(L))); ok,z,mi,t=test(L,n,rg); drin={i0:0}; print("Wurzel %s %d Typen %s %.5f %.0f s"%(wort(REPS[i0]),len(L),"ok" if ok else "OFFEN",mi,t),flush=True)
        if not ok:
            r=int(REPS[i0]); L=np.flatnonzero(S_[i0]<Z["th"]); ok,z,mi,t=mit_wurzel(L,r,n,16); print("   mit Wurzel: %d Typen %s %.5f %.0f s"%(len(L),"ok" if ok else "OFFEN",mi,t),flush=True)
            x=dict(L=L,ok=ok,z=z,mi=mi,wurzeln=drin,wurzel=r)
            if not ok:
                from faelle import mit_faellen
                e=None if os.environ.get("BAUM") else mit_faellen(L,r,n,Z["B"],rang=16,start=z)
                if e is not None: x.update(e[0] if len(e)==1 else dict(ok=True,kette=e,mi=min(y["mi"] for y in e)))
                else:
                    from zwei import loese
                    e=loese(L,r,n,Z["B"])
                    if e is not None: x.update(e)
                print("   mit Wurzel und Faellen: %d Typen %s"%(len(L),"OFFEN" if e is None else "ok, %d Faelle"%len(e if isinstance(e,list) else e["blaetter"])),flush=True)
            aus.append(x); rest.remove(i0); pickle.dump(dict(Z=Z,mengen=aus,leb=leb,N=N),open(ziel,"wb")); continue
        fehl=0; anteil=0.35
        while True:
            K=[]
            for k in rest:
                if k in drin: continue
                q=M[BILDER[:,N[k]]].sum(1); h=int(q.argmax()); K.append((len(N[k])-int(q[h]),k,h))
            for a,k,h in K:
                if a==0: drin[k]=h
            K=sorted([(a/len(N[k])**0.5,a,k,h) for a,k,h in K if a>0]); 
            if not K or fehl>=3: break
            M2=M.copy(); neu={}; zu=max(60,anteil*len(L))
            for _,a,k,h in K:
                im=BILDER[h,N[k]]; b=int((~M2[im]).sum())
                if int(M2.sum())+b-int(M.sum())>zu or int(M2.sum())+b>grenze: 
                    if neu: break
                    continue
                M2[im]=True; neu[k]=h
            if not neu: break
            L2=np.flatnonzero(M2); ok,z2,mi2,t=test(L2,n,rg,z=z,L0=L); print("   + %d Wurzeln -> %d Typen %s %.5f %.0f s"%(len(neu),len(L2),"ok" if ok else "nein",mi2,t),flush=True)
            if ok: M,L,z,mi=M2,L2,z2,mi2; drin.update(neu); fehl=0
            else: fehl+=1; anteil/=2.5
        z,mi=fein(L,n,z,mi); print("   fein %.5f"%mi,flush=True)
        aus.append(dict(L=L,ok=True,z=z,mi=mi,wurzeln=drin)); rest=[k for k in rest if k not in drin]; pickle.dump(dict(Z=Z,mengen=aus,leb=leb,N=N),open(ziel,"wb")); print("Menge %d: %d Typen, %d Wurzeln, Rest %d, %.0f s"%(len(aus),len(L),len(drin),len(rest),time.time()-t0),flush=True)
    pickle.dump(dict(Z=Z,mengen=aus,leb=leb,N=N),open(ziel,"wb")); print("FERTIG n %d: %d Mengen, Summe %d, offen %s, %.0f s"%(n,len(aus),sum(len(x["L"]) for x in aus),[len(x["L"]) for x in aus if not x["ok"]],time.time()-t0),flush=True)
if __name__=="__main__":
    n=int(sys.argv[1]); Z,S=fc_ganz(sys.argv[2],n,bits=int(os.environ.get("BITS",13))); leb=np.flatnonzero(S.min(1)<Z["tot"]); N={int(i):np.union1d(np.flatnonzero(S[i]<Z["th"]),[REPS[i]]) for i in leb}; print("Wurzeln",len(leb),"Summe",sum(map(len,N.values())),"laengste",max(map(len,N.values())),flush=True)
    S_=S; fasse(N,n,int(sys.argv[4]) if len(sys.argv)>4 else 3500,int(sys.argv[5]) if len(sys.argv)>5 else 20,sys.argv[3],Z,leb)
