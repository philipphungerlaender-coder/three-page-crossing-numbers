"""Quadratische Form fuer Listen A u B, A in F0 ohne den ersten Teil des Grundkastens, B = {x} mit x in F1 oder F2, oder B = {x, x'} in F1. Gesucht sind Vektoren in kleinem Rang (Strafverfahren mit L-BFGS),
danach Rundung auf 1/s; Gewichte und Schranken werden nach dem Runden exakt aus den Daten bestimmt.
Aufrufe: nahform.py suche aus.npz rang eps [start.npz]      numerische Loesung (eps = Reserve der Paare in A)
         nahform.py runde loesung.npz aus.pkl rang s        ganzzahlige Vektoren (s = 256)"""
import numpy as np, pickle, sys, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from scipy.optimize import minimize
import typen9 as ty
K9 = os.environ.get("K9", os.path.join(ty.HIER, "..", "..", "..", "BookCrossing", "K9"))
F0, X1, X2 = ty.listen(); D65, nr = ty.vertreter(K9); F = [t for t in F0 if t not in ty.TEILE[0]]; ra = np.array([nr[t] for t in F]); w65 = np.array(sorted(set(ra))); pos = {int(q): i for i, q in enumerate(w65)}; fi = np.array([pos[int(q)] for q in ra])
def zeilen(X):
    C = ty.cmat(X, F); o = np.full((len(X), len(w65)), 99)
    for j, i in enumerate(fi): o[:, i] = np.minimum(o[:, i], C[:, j])
    return o
CT1, CT2, CXI = ty.cmat(X1, F), ty.cmat(X2, F), ty.cmat(X1, X1); DI = D65[np.ix_(w65, w65)]
C1, C2, CXX, DD = zeilen(X1).astype(float), zeilen(X2).astype(float), CXI.astype(float), DI.astype(float); nw, n1, n2 = len(DD), len(C1), len(C2); iu = np.triu_indices(n1); iw = np.triu_indices(nw)
def noetig(n0,G):
    aus=-99
    for n in range(max(15,n0+3),90):
        if n%3!=n0%3: continue
        aus=max(aus,(3 if n%3 else 0)-G*((n-n0)//3))
    return aus
class Prob:
    def __init__(s,lo,hi,r,eps=0.02,saat=0):
        s.lo,s.hi,s.r,s.eps=lo,hi,r,eps; h=min(hi,60); s.n0=np.arange(lo,h+1); s.r1=np.array([noetig(n,1) for n in s.n0],float); s.r2=np.array([noetig(n,2) for n in s.n0],float); s.s1=lo-2; s.s2=lo-3
    def teil(s,x):
        r=s.r; p=0; V=x[p:p+nw*r].reshape(nw,r); p+=nw*r; om=x[p:p+nw]; p+=nw; U=x[p:p+n1*r].reshape(n1,r); p+=n1*r; Y=x[p:p+n2*r].reshape(n2,r); p+=n2*r; return V,om,U,Y,x[p:]
    def start(s,rng,P=None,om=None):
        r=s.r
        if P is not None: ew,Q=np.linalg.eigh(P); V=(Q[:,::-1]*np.sqrt(np.maximum(ew[::-1],0)))[:,:r]
        else: V=rng.standard_normal((nw,r))*0.5
        om=np.zeros(nw)+0.1 if om is None else om
        # U, Y: kleinste Quadrate aus 2 <u, v_w> = 2 C - 6
        A=np.linalg.solve(V.T@V+0.3*np.eye(r),V.T); U=(A@np.minimum(C1-3,2).T).T; Y=(A@np.minimum(C2-3,2).T).T; return np.concatenate([V.ravel(),om,U.ravel(),Y.ravel(),[0.2,7.0,0.2,9.0,0.2,5.0,0.0]])
    def rest(s,x):
        V,om,U,Y,q=s.teil(x); b1,K1,b2,K2,b3,K3,de=q; nv=(V*V).sum(1); G=V@V.T; c1=(2*DD-6-2*G-om[:,None]-om[None])[iw]; br1=6-nv+s.s1*om; br2=6-nv+s.s2*om; q1=2*C1-6-2*U@V.T; q2=2*C2-6-2*Y@V.T; nu=(U*U).sum(1); ny=(Y*Y).sum(1)
        c5=(K2-nu[:,None]-nu[None]-2*U@U.T+2*CXX); a=s.n0; return dict(c1=c1,c2=br1+q1-b1,c3=br2+2*q1-b2,c4=K1-nu,c5=c5,c6=br1+q2-b3,c7=K3-ny,o=om,g1=(a-1)*b1+8-2*s.r1-K1-de,g2=((a-2)*b2+8-2*s.r2-K2-de),g3=(a-1)*b3+8-2*s.r2-K3-de)
    def f(s,x,rho):
        V,om,U,Y,q=s.teil(x); b1,K1,b2,K2,b3,K3,de=q; e=s.eps; R=s.rest(x); h={k:np.maximum(0,(e if k=="c1" else 0)-v) for k,v in R.items()}; h5=h["c5"]; np.fill_diagonal(h5,h5.diagonal())
        val=-de+rho/2*(sum((v**2).sum() for k,v in h.items() if k!="c5")+0.5*(h5**2).sum()+0.5*(h5.diagonal()**2).sum())
        gV=np.zeros_like(V); go=np.zeros(nw); gU=np.zeros_like(U); gY=np.zeros_like(Y); gq=np.zeros(7); gq[6]=-1
        H1=np.zeros((nw,nw)); H1[iw]=h["c1"]; H1=H1+H1.T; # d c1 = -2 (dV V' + V dV') ; c1 fuer i<j und i=j einmal
        gV+=rho*2*H1@V; go+=rho*H1.sum(1)
        # c2
        h2=h["c2"]; sw=h2.sum(0); gV+=rho*(2*sw[:,None]*V+2*h2.T@U); gU+=rho*2*h2@V; go-=rho*s.s1*sw; gq[0]+=rho*sw.sum()
        h3=h["c3"]; sw=h3.sum(0); gV+=rho*(2*sw[:,None]*V+4*h3.T@U); gU+=rho*4*h3@V; go-=rho*s.s2*sw; gq[2]+=rho*sw.sum()
        h4=h["c4"]; gU+=rho*2*h4[:,None]*U; gq[1]-=rho*h4.sum()
        W=h5.copy(); d=W.diagonal().copy(); np.fill_diagonal(W,2*d); su=W.sum(1); gU+=rho*(2*su[:,None]*U+2*W@U); gq[3]-=rho*(0.5*W.sum())
        h6=h["c6"]; sw=h6.sum(0); gV+=rho*(2*sw[:,None]*V+2*h6.T@Y); gY+=rho*2*h6@V; go-=rho*s.s1*sw; gq[4]+=rho*sw.sum()
        h7=h["c7"]; gY+=rho*2*h7[:,None]*Y; gq[5]-=rho*h7.sum()
        go-=rho*h["o"]
        a=s.n0; g=h["g1"]; gq[0]-=rho*((a-1)*g).sum(); gq[1]+=rho*g.sum(); gq[6]+=rho*g.sum(); g=h["g2"]; gq[2]-=rho*((a-2)*g).sum(); gq[3]+=rho*g.sum(); gq[6]+=rho*g.sum(); g=h["g3"]; gq[4]-=rho*((a-1)*g).sum(); gq[5]+=rho*g.sum(); gq[6]+=rho*g.sum()
        return val,np.concatenate([gV.ravel(),go,gU.ravel(),gY.ravel(),gq])
def runde(datei,r,s):
    x=np.load(datei)["x"]; P=Prob(4,99,r); V,om,U,Y,q=P.teil(x); C1,C2,CXX,DD=CT1,CT2,CXI,DI; r1={n:noetig(n,1) for n in range(4,60)}; r2={n:noetig(n,2) for n in range(4,60)}
    # auf Hauptachsen drehen (V'V+U'U+Y'Y), macht hintere Spalten klein
    G=V.T@V*8+U.T@U+Y.T@Y; ew,Q=np.linalg.eigh(G); Q=Q[:,::-1]; V,U,Y=V@Q,U@Q,Y@Q
    E=s*s; Vi,Ui,Yi=[np.rint(A*s).astype(np.int64) for A in (V,U,Y)]
    # Gewichte: kleinste Anhebung, damit 2 E D - 6 E - 2 <v,v'> - w - w' >= 0 gilt
    R=2*E*DD-6*E-2*Vi@Vi.T; wi=np.maximum(0,np.rint(om*E).astype(np.int64))
    for it in range(5000):
        m=(R-wi[:,None]-wi[None]); 
        if m.min()>=0: break
        i,j=np.unravel_index(m.argmin(),m.shape); d=int(-m[i,j])
        if i==j: wi[i]-=(d+1)//2
        else:
            a=min(wi[i],(d+1)//2); b=min(wi[j],d-a); a=min(wi[i],d-b); wi[i]-=a; wi[j]-=b
            if a+b<d: break
    if (R-wi[:,None]-wi[None]).min()<0: print(datei,s,"Paare",(R-wi[:,None]-wi[None]).min()/E); return None,-9
    assert (R-wi[:,None]-wi[None]).min()>=0 and wi.min()>=0,(wi.min(),)
    nv=(Vi*Vi).sum(1); br=6*E-nv
    h1=(br+2*wi)[fi][None]+2*E*C1-6*E-2*Ui@Vi[fi].T; b1=int(h1.min()); K1=int((Ui*Ui).sum(1).max())
    h2=(br+wi)[fi][None]+2*(2*E*C1-6*E-2*Ui@Vi[fi].T); b2=int(h2.min()); nu=(Ui*Ui).sum(1); K2=int((nu[:,None]+nu[None]+2*Ui@Ui.T-2*E*CXX).max())
    h3=(br+2*wi)[fi][None]+2*E*C2-6*E-2*Yi@Vi[fi].T; b3=int(h3.min()); K3=int((Yi*Yi).sum(1).max())
    g1=min(((n-1)*b1+6*E-K1)/E-(2*r1[n]-2) for n in r1); g2=min(((n-2)*b2+6*E-K2)/E-(2*r2[n]-2) for n in r2); g3=min(((n-1)*b3+6*E-K3)/E-(2*r2[n]-2) for n in r2)
    print(datei,"s",s,"b,K",[round(a/E,3) for a in (b1,K1,b2,K2,b3,K3)],"Reste",round(g1,3),round(g2,3),round(g3,3),"groesste Werte",np.abs(Vi).max(),np.abs(Ui).max(),np.abs(Yi).max(),"w",wi.max(),flush=True)
    return dict(E=E,V=Vi,w=wi,U=Ui,Y=Yi,b1=b1,K1=K1,b2=b2,K2=K2,b3=b3,K3=K3,F=F,fi=fi,reps=w65,X1=X1,X2=X2),min(g1,g2,g3)
def suche(aus,r,eps,start=None,rhos=(1,5,25,100,400,1600,6400,25600)):
    p=Prob(4,99,r,eps=eps); x=p.start(np.random.default_rng(0)) if start is None else np.load(start)["x"]; t0=time.time()
    for rho in rhos:
        o=minimize(lambda z:p.f(z,rho),x,jac=True,method="L-BFGS-B",options=dict(maxiter=900,maxfun=1000,maxcor=40)); x=o.x; R=p.rest(x); print("rho",rho,"delta %.3f"%x[-1],"schlechteste %.4f"%min(float(v.min()) for k,v in R.items()),"%.0f s"%(time.time()-t0),flush=True)
    np.savez(aus,x=x)
if __name__=="__main__":
    if sys.argv[1]=="suche": suche(sys.argv[2],int(sys.argv[3]),float(sys.argv[4]),*sys.argv[5:6])
    else: d,g=runde(sys.argv[2],int(sys.argv[4]),int(sys.argv[5])); print("GILT" if g>0 else "gilt nicht"); pickle.dump(d,open(sys.argv[3],"wb"))
