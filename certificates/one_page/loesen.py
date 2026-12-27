"""Loest das semidefinite Programm aus aufstellen.py mit Faktoren von kleinem Rang.
Aufruf: python3 loesen.py k ziel zeilen ausgabe.npz [start.npz]     (Startwerte duerfen zu einer anderen Seitenzahl gehoeren)

Gesucht sind Matrizen Q_P = F_P F_P^T (F_P: 640 x zeilen) und freie Zahlen u mit  v_i = ziel - k^3 c_i + <A_i,Q> + (E u)_i <= 0  fuer alle Bedingungen i.
Erweiterte Lagrange-Funktion: sum max(v+m,0)^2/2 mit Multiplikatoren m >= 0; je Schritt ein gedaempfter Gauss-Newton-Schritt (Verfahren der konjugierten Gradienten).
Die Ausgabe wird alle 300 Schritte gespeichert und kann jederzeit mit runden.py verwendet werden, auch wenn das Ziel noch nicht erreicht ist.
Steht unter "Schranke" mehr als das Ziel und werden "Verletzung" und "Summe m" stetig kleiner, ist das Ziel erreichbar."""
import sys,os,time,numpy as np,numba as nb
from scipy.linalg.blas import ssyrk,ssyr2k,ssymm
@nb.njit(fastmath=True,cache=True)
def mal(ptr,pos,val,Q,ak,out):
    for q in range(len(ak)):
        i=ak[q]; s=np.float32(0)
        for t in range(ptr[i],ptr[i+1]): s+=val[t]*Q[pos[t]]
        out[q]=s
@nb.njit(fastmath=True,cache=True)
def transponiert(ptr,pos,val,w,ak,Y):
    for q in range(len(ak)):
        i=ak[q]; x=w[q]
        for t in range(ptr[i],ptr[i+1]): Y[pos[t]]+=x*val[t]
class Problem:
    def __init__(s,k,zeilen,datei='bedingungen.npz'):
        z=np.load(datei); s.k=k; s.r=zeilen; s.c=(z['c']*k**3).astype(np.float32); s.N=len(s.c); s.ptr,s.pos,s.val=z['ptr'],z['pos'],z['val']; s.b=int(z['n']); s.er,s.ec=z['er'],z['ec']; s.ev=(z['ea']-1.0/k).astype(np.float32); s.ne=int(s.ec.max())+1; s.nF=s.b*640*zeilen; s.n=s.nF+s.ne; s.skal=3.0
    def f(s,x): return [np.asfortranarray(x[i*640*s.r:(i+1)*640*s.r].reshape(640,s.r)) for i in range(s.b)]
    def quad(s,A,B=None): return np.concatenate([(ssyrk(1.0,a,lower=1) if B is None else ssyr2k(1.0,a,b,lower=1)).ravel(order='F') for a,b in zip(A,B or A)])
    def linear(s,u): return (np.bincount(s.er,weights=s.ev*u[s.ec],minlength=s.N)*s.skal).astype(np.float32)
    def wert(s,Q,u,ak): o=np.empty(len(ak),np.float32); mal(s.ptr,s.pos,s.val,Q,ak,o); return o if u is None else o+s.linear(u)[ak]
    def rueck(s,w,ak,A):
        Y=np.zeros(s.b*409600,np.float32); transponiert(s.ptr,s.pos,s.val,w,ak,Y); g=np.empty(s.n,np.float32)
        for i in range(s.b): M=Y[i*409600:(i+1)*409600].reshape(640,640); H=ssymm(1.0,M.T,A[i],lower=1); H+=np.diagonal(M)[:,None]*A[i]; g[i*640*s.r:(i+1)*640*s.r]=np.ascontiguousarray(H).ravel()
        W=np.zeros(s.N,np.float32); W[ak]=w; g[s.nF:]=np.bincount(s.ec,weights=s.ev*W[s.er],minlength=s.ne)*s.skal; return g
def anfang(p,datei):
    """Startwerte: Matrizen ueber die Symmetrien des Musters mitteln und auf die groessten Eigenwerte kuerzen. Dann bleibt jeder Schritt symmetrisch."""
    from aufstellen import bahnen
    V,_,S=bahnen(); m=np.zeros(p.N,np.float32); rng=np.random.default_rng(0)
    if datei: z=np.load(datei); F0,u,k0=z['F'],z['u'],float(z['k'])
    else: F0,u,k0=rng.standard_normal((p.b,640,max(p.r,60))),np.zeros(p.ne),None
    F=np.zeros((p.b,640,p.r))
    for i,P in enumerate(V):
        Q=F0[i].astype(float)@F0[i].T.astype(float); M=np.zeros((640,640))
        for x in S[P,P]: q=np.argsort(np.array(x)); M+=Q[np.ix_(q,q)]/len(S[P,P])
        e,U=np.linalg.eigh(M); e,U=e[::-1][:p.r],U[:,::-1][:,:p.r]; F[i]=U*np.sqrt(np.maximum(e,0))
    if datei:
        if k0!=p.k: F*=(p.k/k0)**1.5; u=u*(p.k/k0)**3
        elif 'm' in z.files: m=z['m'].copy()
    else: A=[np.asfortranarray(f.astype(np.float32)) for f in F]; F*=np.sqrt(0.05*p.k**3/np.abs(p.wert(p.quad(A),None,np.arange(p.N))).mean())
    return np.concatenate([F.ravel(),u]).astype(np.float32),m
class Symmetrie:
    """Eine Symmetrie h des Musters permutiert die 640 Zeilen von F_P und wirkt dabei wie eine orthogonale Matrix O_h auf die Spalten. Das bleibt bei jedem Schritt so,
    nur Rundungsfehler stoeren es. Der Aufruf mittelt sie weg; sonst waechst der unsymmetrische Teil, und der Rang der gemittelten Matrix waere groesser."""
    def __init__(s,p,x):
        from aufstellen import bahnen
        V,_,S=bahnen(); s.p=p; s.H=[]
        for A,P in zip(p.f(x),V):
            A=A.astype(float); L=[]
            for h in S[P,P]: q=np.argsort(np.array(h)); U,_,W=np.linalg.svd(A.T@A[q]); L.append((q,(U@W).astype(np.float32)))
            s.H.append(L)
    def __call__(s,x):
        y=x.copy(); n=640*s.p.r
        for i,L in enumerate(s.H): A=x[i*n:(i+1)*n].reshape(640,s.p.r); y[i*n:(i+1)*n]=(sum(A[q]@O.T for q,O in L)/len(L)).ravel()
        return y
def loesen(k,ziel,zeilen,aus,start=None,schritte=10**6,EPS=1e-7,rand=0.3):
    t0=time.time(); p=Problem(k,zeilen); x,m0=anfang(p,start); alle=np.arange(p.N); D=1e4; menge=None; sym=Symmetrie(p,x); x=sym(x); F=lambda v,rr:0.5*float((np.maximum(v,0).astype(np.float64)**2).sum())+0.5*EPS*rr
    for it in range(schritte):
        if it%30==0:   # Arbeitsmenge: alle Bedingungen, die verletzt oder fast verletzt sind oder einen Multiplikator haben
            if menge is not None: m0[:]=0; m0[menge]=m
            x=sym(x)
            A=p.f(x); roh=p.wert(p.quad(A),x[p.nF:],alle)+ziel-p.c; menge=np.where((roh>-rand)|(m0>0))[0]; m=m0[menge].copy(); v=roh[menge]+m; f=F(v,float(x@x)); fertig=roh.max()<=1e-6 or it==schritte-1
            if it%300==0 or fertig:
                s=float((m.astype(float)*p.c[menge]).sum()/max(1e-9,m.astype(float).sum())); print(f"Schritt {it} {time.time()-t0:.0f}s Verletzung max {roh.max():.4f} Quadratsumme {float((np.maximum(roh,0).astype(float)**2).sum()):.2e} Anzahl {(roh>0).sum()} Summe m {m.sum():.0f} Schranke {s:.5f}",flush=True); np.savez(aus,F=x[:p.nF].reshape(p.b,640,p.r),u=x[p.nF:],m=m0,k=k,ziel=ziel)
            if fertig: return
        if it and it%3==0: roh=v-m; m=np.maximum(v,0); v=roh+m; f=F(v,float(x@x))
        q=np.where(v>0)[0]; ak=menge[q]; g=-(p.rueck(v[q],ak,A)+np.float32(EPS)*x); d=np.zeros_like(x); r=g.copy(); s=r.copy(); rs=float(r@r); r0=rs; n=0; reg=np.float32(EPS+D)
        while n<60 and rs>1e-4*r0:
            h=p.wert(p.quad(A,p.f(s)),s[p.nF:],ak); Hs=p.rueck(h,ak,A)+reg*s; a=rs/float(s@Hs); d+=np.float32(a)*s; r-=np.float32(a)*Hs; rn=float(r@r); s=r+np.float32(rn/rs)*s; rs=rn; n+=1
        Ad=p.f(d); v1=p.wert(p.quad(A,Ad),d[p.nF:],menge); v2=p.wert(p.quad(Ad),None,menge); xx,xd,dd=float(x@x),float(x@d),float(d@d)
        f2,a=min((F(v+np.float32(a)*v1+np.float32(a*a)*v2,xx+2*a*xd+a*a*dd),a) for a in (3.0,2.0,1.4,1.0,0.7,0.5,0.35,0.25,0.12,0.05,0.015))
        if f2<f: x=x+np.float32(a)*sym(d); A=p.f(x); v=v+np.float32(a)*v1+np.float32(a*a)*v2; f=F(v,float(x@x))
        else: a=0
        D=D*10 if a==0 else max(D/2.5,1e-7) if a>=1.4 else max(D/1.5,1e-7) if a>=1 else D if a>=0.5 else D*2
if __name__=="__main__": loesen(float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),sys.argv[4],sys.argv[5] if len(sys.argv)>5 else None,int(os.environ.get('SCHRITTE',10**6)))
