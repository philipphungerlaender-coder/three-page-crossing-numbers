"""Ganzzahlige Funktionale der erzwungenen Gleichungen in den Gitterkoordinaten: fuer K in T und Block b die Matrix B^T N_K B (N_K symmetrisch, <N_K,G> = Summe cnt_ij G_ij).
Ausgabe funktionale.pkl: je Block (zeile, p, q, wert) mit p<=q, wert = Koeffizient von R_pq (fuer p<q einmal gezaehlt)"""
import sys,time,pickle,numpy as np,scipy.sparse as sp
from aufbau import *
if __name__=="__main__":
    D=Daten(); T=np.load(sys.argv[1]); GB=pickle.load(open(sys.argv[2],'rb')); sc=np.array([b['sc'] for b in D.bl]); S=D.MS[T].tocoo(); K=S.row; col=S.col; b=D.blk[col]; I=D.I[col]; J=D.J[col]; w=S.data.astype(float)/sc[b]*np.where(I==J,1.0,np.sqrt(2)); cnt=np.rint(w).astype(np.int64); print('Rundungsfehler der Anzahlen',np.abs(w-cnt).max(),'Anzahlen',np.unique(cnt)[:30])
    out=[]; t0=time.time()
    for q in range(D.nb):
        m=b==q; k=K[m]; i=I[m]; j=J[m]; c=cnt[m]; B=sp.csr_matrix(GB[q]); L=[]
        # Koeffizient von R_pq in sum_{i<=j} c_ij (B R B^T)_ij : sum c_ij (B_ip B_jq + B_iq B_jp) fuer p<q, c_ij B_ip B_jp fuer p=q
        for kk,ii,jj,cc in zip(k,i,j,c):
            a,x=B.indices[B.indptr[ii]:B.indptr[ii+1]],B.data[B.indptr[ii]:B.indptr[ii+1]]; e,y=B.indices[B.indptr[jj]:B.indptr[jj+1]],B.data[B.indptr[jj]:B.indptr[jj+1]]
            for p,u in zip(a,x):
                for r,v in zip(e,y): L.append((kk,min(p,r),max(p,r),cc*u*v))
        if L:
            L=np.array(L,np.int64); key=(L[:,0]*10**8+L[:,1]*10**4+L[:,2]); u,inv=np.unique(key,return_inverse=True); s=np.zeros(len(u),np.int64); np.add.at(s,inv,L[:,3]); nz=s!=0; u=u[nz]; s=s[nz]; out.append((u//10**8,(u//10**4)%10**4,u%10**4,s))
        else: out.append((np.zeros(0,int),)*4)
    pickle.dump(dict(T=T,F=out,c18=np.rint(D.c[T]*18).astype(np.int64)),open('funktionale.pkl','wb')); print('Eintraege je Typ',[sum(len(o[0]) for o,x in zip(out,D.bl) if x['t']==t) for t in ((3,2,0,1),(1,4,1,0),(1,2,1,1))],f'{time.time()-t0:.0f}s')
    # Rang modulo p, Spalten = Paare (Block,p,q)
    import flint
    def rang(bl):
        sp_={}; R=[];Cc=[];V=[]
        for q in bl:
            z,p,r,s=out[q]
            for zz,pp,rr,ss in zip(z,p,r,s): c=sp_.setdefault((q,pp,rr),len(sp_)); R.append(zz);Cc.append(c);V.append(ss)
        M=sp.csr_matrix((V,(R,Cc)),shape=(len(T),len(sp_))); P=2**31-1
        # Zufallsprojektion der Spalten auf 1500, dann Rang mod P
        rng=np.random.default_rng(1); X=rng.integers(0,2**15,(len(sp_),1500)); A=np.asarray(M@X)%P; return flint.nmod_mat(len(T),1500,[int(x) for x in A.ravel()],P).rank(),len(sp_)
    ty=lambda t:[q for q,x in enumerate(D.bl) if x['t']==t]
    print('Rang nur Typ (3,2)',rang(ty((3,2,0,1))),'nur (1,4)',rang(ty((1,4,1,0))),'nur (1,2)',rang(ty((1,2,1,1))),'alle',rang(range(D.nb)))
