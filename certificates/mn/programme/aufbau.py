"""Gemeinsame Daten fuer das Innere-Punkte-Verfahren: Matrizen (aus m34.npz), Bahnen der Flaggen unter dem Stabilisator, SA, SB."""
import sys,os,time,pickle,ctypes,numpy as np, scipy.sparse as sps
HIER=os.path.dirname(os.path.abspath(__file__))
import warnings
CS=ctypes.CDLL(os.path.join(HIER,'schur.so')); CP=ctypes.CDLL(os.path.join(HIER,'sp.so')); P=lambda a:a.ctypes.data_as(ctypes.c_void_p); I64=ctypes.c_int64
def gleich(konf,N):
    SA=np.zeros(N); SB=np.zeros(N); o=0
    for w,pa,pb,D in konf:
        k=D.shape[2]; D=D.astype(np.int8); a=np.zeros(k); b=np.zeros(k); p_,r_=D.shape[:2]
        for i in range(p_):
            for p in range(r_):
                for q in range(p): a+=D[i,p]==D[i,q]
        for p in range(r_):
            for i in range(p_):
                for j in range(i): b+=D[i,p]==D[j,p]
        SA[o:o+k]=3*a/(p_*r_*(r_-1)/2)-1; SB[o:o+k]=3*b/(r_*p_*(p_-1)/2)-1; o+=k
    return SA,SB
def bahnen(perms,n):
    """Bahnvertreter und Bahngroessen"""
    lab=np.arange(n)
    while True:
        neu=lab.copy()
        for g in perms: np.minimum.at(neu,g,lab); neu=np.minimum(neu,lab[g])
        if (neu==lab).all(): break
        lab=neu
    rep,inv,cnt=np.unique(lab,return_inverse=True,return_counts=True); return rep.astype(np.int32),cnt.astype(float)
class Daten:
    def __init__(s,npz='m34.npz',pkl='b34.pkl',perm='perm34.pkl'):
        z=np.load(npz); B=pickle.load(open(pkl,'rb')); s.bl=B['bl']; s.konf=B['konf']; s.N=B['N']; s.c=z['c']; s.ip,s.ix,s.v,s.tp,s.tx,s.tv=[z[k] for k in ('ip','ix','v','tp','tx','tv')]; s.nq=len(s.tp)-1
        s.SA,s.SB=gleich(s.konf,s.N); s.MS=sps.csr_matrix((s.v,s.ix,s.ip),shape=(s.N,s.nq),copy=False)
        if not os.path.exists(perm):
            from loeser import gruppe
            G=[gruppe(b['typ'],3,b['flaggen'],b['t'][0],b['t'][1]) for b in s.bl]; pickle.dump(G,open(perm,'wb'))
        G=pickle.load(open(perm,'rb')); s.G=G; s.nb=len(s.bl); s.n=np.array([b['n'] for b in s.bl]); s.off=np.array([b['off'] for b in s.bl]+[s.nq]); s.blk=np.repeat(np.arange(s.nb,dtype=np.int16),np.diff(s.off)); s.I=np.concatenate([np.triu_indices(m)[0] for m in s.n]).astype(np.int32); s.J=np.concatenate([np.triu_indices(m)[1] for m in s.n]).astype(np.int32)
        s.f=np.where(s.I==s.J,1.0,1/np.sqrt(2)); s.rep=[];s.gew=[]
        for g,m in zip(G,s.n): r,w=bahnen(g,m); s.rep.append(r); s.gew.append(w)
    def smat(s,q):
        out=[]
        for b in range(s.nb):
            a,e=s.off[b],s.off[b+1]; n=s.n[b]; X=np.zeros((n,n)); I,J=s.I[a:e],s.J[a:e]; t=q[a:e]*s.f[a:e]; X[I,J]=t; X[J,I]=t; out.append(X)
        return out
    def svec(s,X):
        q=np.empty(s.nq)
        for b in range(s.nb): a,e=s.off[b],s.off[b+1]; q[a:e]=X[b][s.I[a:e],s.J[a:e]]/s.f[a:e]
        return q
    def mv(s,q,sub=None):
        S=sub if sub is not None else dict(n=s.N,ip=s.ip,ix=s.ix,v=s.v); y=np.empty(S['n']); CP.spmv(I64(S['n']),P(S['ip']),P(S['ix']),P(S['v']),P(q),P(y)); return y
    def mtv(s,w,sub=None):
        S=sub if sub is not None else dict(tp=s.tp,tx=s.tx,tv=s.tv); y=np.empty(s.nq); CP.spmv(I64(s.nq),P(S['tp']),P(S['tx']),P(S['tv']),P(w),P(y)); return y
    def teil(s,rows):
        S=s.MS[rows]; T=S.T.tocsr(); S.sort_indices(); m=len(rows); sub=dict(rows=rows,n=m,ip=S.indptr.astype(np.int64),ix=S.indices.astype(np.int32),v=S.data.astype(np.float32),tp=T.indptr.astype(np.int64),tx=T.indices.astype(np.int32),tv=T.data.astype(np.float32))
        K=np.repeat(np.arange(m,dtype=np.int32),np.diff(sub['ip'])); col=sub['ix']; bb=s.blk[col]; o=np.argsort(bb,kind='stable'); K=K[o]; col=col[o]; val=sub['v'][o].astype(float)*s.f[col]; cut=np.searchsorted(bb[o],np.arange(s.nb+1)); sub['bl']=[]
        for b in range(s.nb):
            a,e=cut[b],cut[b+1]
            if a==e: sub['bl'].append(None); continue
            k=K[a:e]; i=s.I[col[a:e]]; j=s.J[col[a:e]]; x=val[a:e]; nd=i!=j; kk=np.concatenate([k,k[nd]]); ii=np.concatenate([i,j[nd]]); jj=np.concatenate([j,i[nd]]); xx=np.concatenate([x,x[nd]]); o2=np.lexsort((jj,ii,kk)); kk,ii,jj,xx=kk[o2],ii[o2],jj[o2],xx[o2]
            con,st=np.unique(kk,return_index=True); fp=np.append(st,len(kk)).astype(np.int64); neu=np.ones(len(kk),bool); neu[1:]=(kk[1:]!=kk[:-1])|(ii[1:]!=ii[:-1]); kz=np.add.reduceat(neu.astype(np.int64),st).max()
            n=s.n[b]; ri=np.full(n,-1,np.int64); ri[s.rep[b]]=np.arange(len(s.rep[b])); w=np.zeros(n); w[s.rep[b]]=s.gew[b]; m2=ri[ii]>=0; cnt=np.add.reduceat(m2.astype(np.int64),st); rp=np.concatenate([[0],np.cumsum(cnt)]).astype(np.int64)
            sub['bl'].append(dict(con=con.astype(np.int32),fp=fp,fi=ii.astype(np.int32),fj=jj.astype(np.int32),fa=xx.copy(),rp=rp,ro=(ri[ii[m2]]*n+jj[m2]).astype(np.int32),ra=xx[m2]*w[ii[m2]],kmax=int(kz)))
        return sub
    def schur(s,sub,X,Zi,S,zeiten=None):
        m=sub['n']; S[:]=0
        for b in range(s.nb):
            e=sub['bl'][b]
            if e is None: continue
            t0=time.time(); n=int(s.n[b]); r=s.rep[b]; CS.schur_block(I64(n),I64(len(r)),P(r),P(X[b]),P(Zi[b]),I64(len(e['con'])),P(e['con']),P(e['fp']),P(e['fi']),P(e['fj']),P(e['fa']),P(e['rp']),P(e['ro']),P(e['ra']),I64(m),P(S),I64(e['kmax']))
            if zeiten is not None: zeiten[int(n)]=zeiten.get(int(n),0)+time.time()-t0
