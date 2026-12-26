"""Exaktes Zertifikat fuer die Listen F(A): C - lam >= P, cmin - lam >= P_ss, P - e cl psd, P verschwindet auf allen Loesungen mit Q = 0.
Aufruf: m name e(Bruch) nenner sekunden [Klasse der Luecken ausserhalb der Vielfachen von k, z. B. 1:0,5:0]   Ergebnis C2_m_name.pkl"""
import numpy as np, scipy.sparse as sp, sys, clarabel, time, pickle
from fractions import Fraction as Fr
from flint import fmpz_mat, fmpq_mat, fmpq
def sammeln(M, lam, cm, sek, seed=0):
    N=len(M); B=(M-lam).astype(int); U=(np.diag(M)-cm).astype(int); rng=np.random.default_rng(seed); S={}; t0=time.time(); mn=9
    while time.time()-t0<sek:
        z=np.zeros(N,int); g=-U.copy(); q=0; T0=rng.uniform(1,5)*(1 if lam==1 else 2)
        for it in range(5000):
            T=T0*(1-it/5000)+0.3; i=rng.integers(N); e=1 if rng.random()<0.5 else -1
            if e<0 and z[i]==0: continue
            dq=e*g[i]+B[i,i]; j=-1
            if rng.random()<0.6:
                j=rng.integers(N); e2=-e
                if (e2<0 and z[j]==0) or j==i: continue
                dq+=e2*g[j]+B[j,j]+2*e*e2*B[i,j]
            if dq<=0 or rng.random()<np.exp(-dq/T):
                z[i]+=e; g=g+2*e*B[i]
                if j>=0: z[j]+=e2; g=g+2*e2*B[j]
                q+=dq
                if 0<z.sum(): mn=min(mn,q)
                if q<=0 and 0<z.sum()<40: S[tuple(z)]=int(q)
    Z=np.array(list(S)); return Z,np.array(list(S.values())),mn
def kern_ganz(W):
    """Gitterbasis der ganzzahligen Vektoren, die auf allen Zeilen von W verschwinden"""
    n=W.shape[1]; G=fmpz_mat((W.T@W).astype(object).tolist()); K,r=G.nullspace()
    if r==0: return np.zeros((0,n),int)
    B=fmpz_mat([[int(K[i,j]) for i in range(n)] for j in range(r)]); K2,r2=B.nullspace(); C=[[int(K2[i,j]) for i in range(n)] for j in range(r2)]; T=fmpz_mat([[C[j][i] for j in range(r2)]+[int(i==k) for k in range(n)] for i in range(n)]).hnf()
    ker=[[int(T[i,r2+k]) for k in range(n)] for i in range(n) if all(int(T[i,j])==0 for j in range(r2))]; ker=fmpz_mat(ker).lll(); ker=np.array([[int(ker[i,j]) for j in range(n)] for i in range(ker.nrows())]); assert np.abs(ker@W.T).max()==0; return ker
def ldl(P):
    n=len(P); A=[list(z) for z in P]; aus=[]
    while True:
        k=max(range(n),key=lambda i:A[i][i]); d=A[k][k]
        if any(A[i][i]<0 for i in range(n)): return None
        if d==0: return aus if all(A[i][j]==0 for i in range(n) for j in range(n)) else None
        w=[A[i][k]/d for i in range(n)]; aus.append((d,w))
        for i in range(n):
            if w[i]!=0:
                for j in range(n): A[i][j]-=d*w[i]*w[j]
if __name__=="__main__":
    m,name,e,D,sek=int(sys.argv[1]),sys.argv[2],Fr(sys.argv[3]),int(sys.argv[4]),float(sys.argv[5]); z=np.load(f"FE{m}_{name}.npz"); M=z["M"]; L=[str(x) for x in z["L"]]; g=z["g"]; N=len(L); lam=m*(m-3)//18; cm=m*(m-3)//6; k3=m//3; kl=np.where(g%k3==0,g//k3,-1)
    for a in (sys.argv[6].split(",") if len(sys.argv)>6 else []): x,y=a.split(":"); kl[g==int(x)]=int(y)
    assert kl.min()>=0; cl=np.where(kl[:,None]==kl[None],2,-1); Z,qv,mn=sammeln(M,lam,cm,sek); print(m,name,"N",N,"Loesungen",len(Z),"kleinstes Q",mn,"n",np.unique(Z.sum(1))[:8]); assert mn==0
    sup=np.flatnonzero(Z.sum(0)>0); non=np.setdiff1d(np.arange(N),sup); ker=kern_ganz(Z[:,sup]); r1=len(ker); r=r1+len(non); V=np.zeros((N,r),int); V[sup,:r1]=ker.T; V[non,r1+np.arange(len(non))]=1; print("Traeger",len(sup),"Dimension",r1,"+",len(non))
    # cl = V Gcl V^T
    Vq=fmpq_mat(fmpz_mat(V.tolist())); inv=(Vq.transpose()*Vq).inv()*Vq.transpose(); Gcl=inv*fmpq_mat(fmpz_mat(cl.tolist()))*inv.transpose(); assert Vq*Gcl*Vq.transpose()==fmpq_mat(fmpz_mat(cl.tolist())),"cl nicht im Raum"; Gc=np.array([[float(Gcl[i,j].p)/float(Gcl[i,j].q) for j in range(r)] for i in range(r)])
    B=(M-lam).astype(int); B[np.arange(N),np.arange(N)]=cm-lam; fo=np.zeros((N,N),bool)
    for x in Z: s=np.flatnonzero(x); fo[np.ix_(s,s)]=True
    F1=Z@(M-lam).astype(int); assert F1[Z>0].max()<=max(0,F1[Z>0].max())        # erste Ordnung: Summe z_y (C_xy - lam); 0 erzwingt Gleichheit an allen y der Loesung
    Bd=(M-lam).astype(int)
    for k,x in enumerate(Z):
        s_=np.flatnonzero(x); w=np.flatnonzero((F1[k]==0)&(x==0)); fo[np.ix_(w,s_)]=True; fo[np.ix_(s_,w)]=True
    for i in range(N):                                                         # (i,i): Diagonale scharf, wenn der Typ vorkommt
        fo[i,i]=Z[:,i].max()>0
    # SDP: max t, G = Y + t I, Y + ... ; Variablen svec(G), t
    iu=[(i,j) for j in range(r) for i in range(j+1)]; nv=len(iu)+1; s2=np.sqrt(2); R=[];C_=[];X=[];b=[];ro=0; eq=[];pos={p:k for k,p in enumerate(iu)}
    def zeile(i,j):
        a={}; 
        for p in np.flatnonzero(V[i]):
            for q in np.flatnonzero(V[j]): key=(min(p,q),max(p,q)); a[pos[key]]=a.get(pos[key],0)+int(V[i,p]*V[j,q])
        return {k:v for k,v in a.items() if v}
    GL=[]; UG=[]; UR=[]; tr_=np.zeros(N,bool); tr_[sup]=True
    for i in range(N):
        for j in range(i,N): (GL if fo[i,j] else UG).append((zeile(i,j),int(B[i,j]))); (UR.append(0.0 if tr_[i] and tr_[j] else 1.0) if not fo[i,j] else None)
    sk=np.array([1.0 if i==j else 1/s2 for i,j in iu])                          # G_ij = sk * x
    for a,c in GL+UG:
        for k,v in a.items(): R.append(ro); C_.append(k); X.append(v*sk[k])
        if ro>=len(GL) and UR[ro-len(GL)]: R.append(ro); C_.append(nv-1); X.append(1.0)
        b.append(c); ro+=1
    # PSD: G - e Gcl - t I >= 0
    A1=sp.csc_matrix((X,(R,C_)),shape=(ro,nv)); I_=sp.lil_matrix((len(iu),nv)); h=np.zeros(len(iu))
    for k,(i,j) in enumerate(iu): I_[k,k]=-1.0; h[k]=-float(e)*Gc[i,j]*(1 if i==j else s2); I_[k,nv-1]=1.0 if i==j else 0.0
    A=sp.vstack([A1,I_.tocsc()]).tocsc(); q=np.zeros(nv); q[-1]=-1; st=clarabel.DefaultSettings(); st.verbose=False; st.max_iter=200; t0=time.time(); sol=clarabel.DefaultSolver(sp.csc_matrix((nv,nv)),q,A,np.concatenate([b,h]),[clarabel.ZeroConeT(len(GL)),clarabel.NonnegativeConeT(len(UG)),clarabel.PSDTriangleConeT(r)],st).solve(); x=np.array(sol.x); print(sol.status,"t",x[-1],"Gleichungen",len(GL),round(time.time()-t0),"s",flush=True); assert x[-1]>0
    gn=x[:-1]*sk
    # exakt: Gleichungen A g = b, ganzzahlige Kernbasis
    Ae=np.zeros((len(GL),len(iu)),dtype=object); be=[]
    for i,(a,c) in enumerate(GL):
        for k,v in a.items(): Ae[i,k]=v
        be.append(c)
    Aq=fmpq_mat(fmpz_mat([[int(v) for v in z] for z in Ae])); bq=fmpq_mat(len(be),1,[fmpq(c) for c in be]); aug=fmpq_mat(len(be),len(iu)+1,[fmpq(int(Ae[i,j])) if j<len(iu) else fmpq(be[i]) for i in range(len(be)) for j in range(len(iu)+1)]); rr,rk=aug.rref(); piv=[]; 
    for i in range(rk):
        j=next(j for j in range(len(iu)+1) if rr[i,j]!=0); assert j<len(iu),"unloesbar"; piv.append(j)
    frei=[j for j in range(len(iu)) if j not in set(piv)]; ge=[None]*len(iu)
    for j in frei: ge[j]=Fr(round(gn[j]*D),D)
    for i,j in enumerate(piv): ge[j]=Fr(int(rr[i,len(iu)].p),int(rr[i,len(iu)].q))-sum(Fr(int(rr[i,l].p),int(rr[i,l].q))*ge[l] for l in frei if rr[i,l]!=0)
    print("Rang der Gleichungen",rk,"frei",len(frei),"groesste Rundungsabweichung",max(abs(float(a)-b_) for a,b_ in zip(ge,gn)),"Nenner",int(np.lcm.reduce([a.denominator for a in ge])))
    G=[[None]*r for _ in range(r)]
    for k,(i,j) in enumerate(iu): G[i][j]=G[j][i]=ge[k]
    G2=[[G[i][j]-e*Fr(int(Gcl[i,j].p),int(Gcl[i,j].q)) for j in range(r)] for i in range(r)]; T=ldl(G2); print("psd",T is not None,"Rang",len(T) if T else None); assert T
    W=[(d,[sum(Fr(int(V[i,p]))*w[p] for p in np.flatnonzero(V[i])) for i in range(N)]) for d,w in T]
    from math import lcm,gcd
    aus=[]
    for d,w in W: q_=lcm(*[a.denominator for a in w]); v=[int(a*q_) for a in w]; t_=gcd(*v); v=[a//t_ for a in v]; aus.append((d*Fr(t_*t_,q_*q_),v))
    E=lcm(*[d.denominator for d,_ in aus],e.denominator); ga=[int(d*E) for d,_ in aus]; vs=[v for _,v in aus]; Q=np.zeros((N,N),dtype=object)
    for a,v in zip(ga,vs): v=np.array(v,dtype=object); Q=Q+a*np.outer(v,v)
    Q=Q+int(e*E)*cl.astype(object); sl=E*B.astype(object)-Q; mi=min(int(x) for x in sl.reshape(-1)); print("kleinster Schlupf",mi,"E",E.bit_length(),"bit, groesste Zahl",max(abs(a) for v in vs for a in v).bit_length(),"bit, Gewichte",max(ga).bit_length(),"bit"); assert mi>=0
    pickle.dump(dict(m=m,name=name,L=L,g=g,f=z["f"],kl=kl,E=E,e=int(e*E),ga=ga,vs=vs),open(f"C2_{m}_{name}.pkl","wb"))
