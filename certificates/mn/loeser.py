"""Semidefinites Programm der Flaggenalgebra fuer k-Seiten-Zeichnungen von K_{m,n} (m,n -> unendlich), ADMM mit Symmetriezerlegung und ausgeduennten Konfigurationen.
Aufruf: p r k sekunden "[(p0,r0,p1,r1),...]" datei [start] ; Konfigurationen mit p + r Knoten, Typen mit p0 + r0 Wurzeln und Erweiterung um p1 + r1 Knoten"""
import sys,time,itertools,os,numpy as np, scipy.sparse as sp
from konfigurationen import Flag
def typnormal(wort,tc,k):
    """kleinster Vertreter eines Wurzeltyps unter Drehung, Spiegelung, Farben (gleicher Anfangsbuchstabe)"""
    n=len(wort); ia=[i for i,x in enumerate(wort) if x==0]; ib=[i for i,x in enumerate(wort) if x==1]; p0,r0=len(ia),len(ib)
    dig=[(tc//k**(p0*r0-1-i))%k for i in range(p0*r0)]; D={(ia[a],ib[b]):dig[a*r0+b] for a in range(p0) for b in range(r0)}; best=None; stab=[]
    for re in (0,1):
        for j in range(n):
            o=[(j-i)%n if re else (j+i)%n for i in range(n)]; w=tuple(wort[x] for x in o)
            if w[0]!=wort[0]: continue
            na=[x for x in o if wort[x]==0]; nb=[x for x in o if wort[x]==1]; mp={}; c=0
            for a in na:
                for b in nb: d=D[(a,b)]; mp.setdefault(d,len(mp)); c=c*k+mp[d]
            key=(w,c); stab.append((key,re,j,mp))
            if best is None or key<best: best=key
    return best,stab
class Block:
    def __init__(s,b,k,p1,r1):
        s.typ=b['typ']; s.n=b['n']; s.b=b
def gruppe(typ,k,flaggen,ra_n,rb_n):
    """Permutationen der Flaggen (lg,code) unter dem Stabilisator des Typs"""
    wort,tc=typ; n=len(wort); best,stab=typnormal(wort,tc,k); ia=[i for i,x in enumerate(wort) if x==0]; ib=[i for i,x in enumerate(wort) if x==1]; p0,r0=len(ia),len(ib); idx={f:i for i,f in enumerate(flaggen)}; G=[]
    for key,re,j,mp in stab:
        if key!=(wort,tc): continue
        frei=[c for c in range(k) if c not in mp]; ziel=[c for c in range(k) if c not in mp.values()]
        o=[(j-i)%n if re else (j+i)%n for i in range(n)]; na=[x for x in o if wort[x]==0]; nb=[x for x in o if wort[x]==1]   # neue Nummer -> alte Wurzelstelle
        alt_a={x:i for i,x in enumerate(ia)}; alt_b={x:i for i,x in enumerate(ib)}
        for per in itertools.permutations(ziel):
            pi=dict(mp); pi.update(dict(zip(frei,per))); perm=[]
            for lg,code in flaggen:
                # Ziffern lesen
                L=len(lg); nz=sum(r0 if t==0 else p0 for _,t in lg)+sum(1 for x in lg for y in lg if x[1]==0 and y[1]==1); dg=[(code//k**(nz-1-i))%k for i in range(nz)]; q=0; col=[]
                for g,t in lg: m=r0 if t==0 else p0; col.append(dg[q:q+m]); q+=m
                ee={}
                for x in range(L):
                    for y in range(L):
                        if lg[x][1]==0 and lg[y][1]==1: ee[(x,y)]=dg[q]; q+=1
                # neue Lage: lg-Index g = Zahl der Wurzeln davor (1..n), Luecke zwischen Wurzel g-1 und g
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
                perm.append(idx[(lg2,c)])
            G.append(np.array(perm))
    return G
def basen(G,n,rng):
    """symmetrieangepasste Basen: Liste (Basisvektoren je Komponente: Liste von n x m), Rueckfall: ganze Eigenraumsumme"""
    if len(G)==1: return [[np.eye(n)]]
    def inv(X): return sum(X[np.ix_(g,g)] for g in G)/len(G)
    A=rng.standard_normal((n,n)); A=inv(A+A.T); e,V=np.linalg.eigh(A); gr=[]; i=0
    while i<n:
        j=i+1
        while j<n and e[j]-e[j-1]<1e-7: j+=1
        gr.append(V[:,i:j]); i=j
    B=rng.standard_normal((n,n)); B=inv(B+B.T); C=rng.standard_normal((n,n)); C=inv(C+C.T); frei=list(range(len(gr))); out=[]
    while frei:
        a=frei[0]; E=gr[a]; d=E.shape[1]; kl=[a]; W=[E]; BE=B@E
        for x in frei[1:]:
            if gr[x].shape[1]!=d: continue
            M=gr[x].T@BE
            if np.abs(M).max()>1e-6: kl.append(x); f=np.sqrt((M**2).sum()/d); W.append(gr[x]@(M/f))
        frei=[x for x in frei if x not in kl]
        # Pruefung reeller Typ
        ok=True
        for x in W[:3]:
            for y in W[:3]:
                M=x.T@C@y
                if np.abs(M-np.eye(d)*M[0,0]).max()>1e-6: ok=False
        if ok: out.append([np.stack([w[:,l] for w in W],1) for l in range(d)])
        else: out.append([np.concatenate(W,1)])
    assert abs(sum(sum(x.shape[1] for x in b) for b in out)-n)==0
    return out
class Loeser:
    def __init__(s,p,r,k,liste,laut=True):
        t0=time.time(); s.S=S=Flag(p,r,k); s.k=k; rng=np.random.default_rng(0); rows=[];cols=[];vals=[];off=0; s.bl=[]
        for t in liste:
            na=0
            for b in S.bloecke(*t):
                if typnormal(b['typ'][0],b['typ'][1],k)[0]!=b['typ']: continue
                n=b['n']; I,J=np.triu_indices(n); iu=np.full((n,n),-1,np.int64); iu[I,J]=np.arange(len(I)); a,c2=np.minimum(b['I'],b['J']),np.maximum(b['I'],b['J']); v=np.where(a==c2,b['v'],b['v']/np.sqrt(2)); sc=1/np.sqrt((v**2).sum()/S.N)
                rows.append(b['K']); cols.append(off+iu[a,c2]); vals.append((v*sc).astype(np.float32)); G=gruppe(b['typ'],k,b['flaggen'],t[0],t[1]); Bs=basen(G,n,rng); s.bl.append(dict(typ=b['typ'],t=t,n=n,off=off,L=len(I),sc=sc,B=Bs,flaggen=b['flaggen'],I=I,J=J,f=np.where(I==J,1.0,1/np.sqrt(2)))); off+=len(I); na+=1
            if laut: print("Wurzeln",t[:2],"dazu",t[2:],"Typen",na,"Groesse",s.bl[-1]['n'],"Zerlegung z.B.",[(len(x),x[0].shape[1]) for x in s.bl[-1]['B']],f"{time.time()-t0:.0f}s",flush=True)
        s.nv=off; s.M0=sp.csr_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(S.N,off)); s.c0=S.c; s.akt=np.arange(S.N); s.setz(s.akt)
        print("N",S.N,"Variablen",off,"Eintraege",s.M0.nnz,f"{time.time()-t0:.0f}s",flush=True)
    def setz(s,akt):
        s.akt=akt; s.M=s.M0[akt].astype(np.float64); s.Mt=s.M.T.tocsr(); s.c=s.c0[akt]; s.N=len(akt)
    def op(s,x): return x+s.M@(s.Mt@x)
    def cg(s,b,x,tol,mx=200):
        r=b-s.op(x); p=r.copy(); rs=r@r; it=0
        while np.sqrt(rs)>tol and it<mx: Ap=s.op(p); a=rs/(p@Ap); x=x+a*p; r=r-a*Ap; rn=r@r; p=r+rn/rs*p; rs=rn; it+=1
        return x,it
    def psd(s,T):
        Z=np.empty_like(T)
        for b in s.bl:
            n=b['n']; X=np.zeros((n,n)); X[b['I'],b['J']]=T[b['off']:b['off']+b['L']]*b['f']; X[b['J'],b['I']]=X[b['I'],b['J']]; W=np.zeros((n,n))
            for V in b['B']:
                A=V[0].T@(X@V[0]); e,Q=np.linalg.eigh((A+A.T)/2); po=e>0
                if po.any():
                    A=(Q[:,po]*e[po])@Q[:,po].T
                    for v in V: W+=v@A@v.T
            Z[b['off']:b['off']+b['L']]=W[b['I'],b['J']]/b['f']
        return Z
    def lauf(s,sek,rho=3.0,datei=None,start=None,laut=50,frei=100000,duenn=300):
        t0=time.time(); y=np.ones(s.N)/s.N; w=y.copy(); uw=np.zeros(s.N); Z=s.Mt@y; U=np.zeros(s.nv)
        if start and os.path.exists(start):
            z=np.load(start); U=z['U']; Z=z['Z']; rho=float(z['rho']); s.setz(z['akt']); y,w,uw=z['y'],z['w'],z['uw']; print("Start",start,s.N,flush=True)
        e=np.ones(s.N); Ae,_=s.cg(e,e*0,1e-7*np.sqrt(s.N),400); eAe=e@Ae; x=y.copy(); best=-9; it=0; ncg=0; res=1e-3
        while True:
            it+=1; rhs=(w-uw)-s.c/rho+s.M@(Z-U); x,nc=s.cg(rhs,x,1e-2*res,30); ncg+=nc; y=x-Ae*((e@x-1)/eAe)
            wa=w; w=np.maximum(0,y+uw); uw=uw+y-w; G=s.Mt@y; Za=Z; Z=s.psd(G+U); U=U+G-Z
            pr=np.sqrt(((G-Z)**2).sum()+((y-w)**2).sum()); du=rho*np.sqrt(((Z-Za)**2).sum()+((w-wa)**2).sum()); res=max(1e-10,min(pr,du/rho))
            if it%laut==0 or time.time()-t0>sek:
                q=s.psd(-U); sl=s.c0-rho*(s.M0@q); lam=sl.min(); best=max(best,lam)
                print(f"it {it} {time.time()-t0:.0f}s Wert {s.c@y:.6f} Schranke {lam:.6f} (beste {best:.6f}) prim {pr:.1e} dual {du:.1e} rho {rho:.2e} cg {ncg/it:.1f} aktiv {s.N} Traeger {(w>1e-6).sum()}",flush=True)
                if datei: np.savez(datei,U=U,Z=Z,rho=rho,akt=s.akt,y=y,w=w,uw=uw,lam=lam)
                if time.time()-t0>sek: break
                if it%duenn==0:
                    # Konfigurationen mit grossem Abstand weglassen, verletzte aufnehmen
                    voll=np.zeros(s.S.N); vw=voll.copy(); vu=voll.copy(); voll[s.akt]=y; vw[s.akt]=w; vu[s.akt]=uw; med=np.quantile(sl,0.02); neu=np.where((sl<max(lam+0.02,med))|(vw>1e-9))[0]
                    if len(neu)<0.8*s.N or len(np.setdiff1d(neu,s.akt)):
                        s.setz(neu); y,w,uw=voll[neu],vw[neu],vu[neu]; e=np.ones(s.N); Ae,_=s.cg(e,e*0,1e-7*np.sqrt(s.N),400); eAe=e@Ae; x=y.copy()
                if it<frei:
                    if pr>4*du: rho*=1.4; uw/=1.4; U/=1.4
                    elif du>4*pr: rho/=1.4; uw*=1.4; U*=1.4
        return best
if __name__=="__main__":
    p,r,k=map(int,sys.argv[1:4]); sek=float(sys.argv[4]); liste=eval(sys.argv[5]); datei=sys.argv[6]; start=sys.argv[7] if len(sys.argv)>7 else None
    L=Loeser(p,r,k,liste); b=L.lauf(sek,datei=datei,start=start); print("Ergebnis",p,r,k,b,flush=True)
