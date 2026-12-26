"""Grundfunktionen fuer das Newton-Verfahren mit niedrigem Rang: Q_tau = R R^T je Typ, Bilder unter den Matrizen aus m34.npz. Braucht sp.so (aus sp.cpp)."""
import sys,os,time,pickle,ctypes,numpy as np, scipy.sparse as sps
C=ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'sp.so')); P=lambda a:a.ctypes.data_as(ctypes.c_void_p)
z=np.load('m34.npz'); B=pickle.load(open('b34.pkl','rb')); bl=B['bl']; N=B['N']; c=z['c']
ip,ix,v,tp,tx,tv=[z[k] for k in ('ip','ix','v','tp','tx','tv')]; nq=len(tp)-1
MS=sps.csr_matrix((v,ix,ip),shape=(N,nq),copy=False)
# Zusatzterme: gleiche Seite zweier Kanten an einem a-Knoten bzw. an einem b-Knoten, GA und GB sind die Gewichte (Anteile von A)
def gleich():
    """Mittel von 3*[gleiche Seite]-1 ueber alle Kantenpaare an einem a-Knoten (SA) bzw. b-Knoten (SB), je Konfiguration"""
    SA=np.zeros(N); SB=np.zeros(N); o=0
    for w,pa,pb,D in B['konf']:
        k=D.shape[2]; D=D.astype(np.int8); a=np.zeros(k); b=np.zeros(k)
        for i in range(3):
            for p in range(4):
                for q in range(p): a+=D[i,p]==D[i,q]
        for p in range(4):
            for i in range(3):
                for j in range(i): b+=D[i,p]==D[j,p]
        SA[o:o+k]=3*a/18-1; SB[o:o+k]=3*b/12-1; o+=k
    return SA,SB
GA,GB=float(eval(os.environ.get('GA','0'))),float(eval(os.environ.get('GB','0')))
if GA or GB: SA,SB=gleich(); c=c-2*GA*SA-2*GB*SB
nb=len(bl); n=np.array([b['n'] for b in bl],np.int64); oq=np.array([b['off'] for b in bl],np.int64)
class Op:
    def __init__(s,rk):
        s.r=np.array(rk,np.int64); s.oR=np.concatenate([[0],np.cumsum(n*s.r)])[:-1].astype(np.int64); s.nR=int((n*s.r).sum())
    def sv(s,A,D): q=np.empty(nq); C.svec2(nb,P(n),P(s.r),P(s.oR),P(oq),P(A),P(D),P(q)); return q
    def sr(s,g,R): Y=np.empty(s.nR); C.smatR(nb,P(n),P(s.r),P(s.oR),P(oq),P(g),P(R),P(Y)); return Y
def mv(q,sub=None):
    if sub is None: y=np.empty(N); C.spmv(ctypes.c_int64(N),P(ip),P(ix),P(v),P(q),P(y)); return y
    y=np.empty(sub['n']); C.spmv(ctypes.c_int64(sub['n']),P(sub['ip']),P(sub['ix']),P(sub['v']),P(q),P(y)); return y
def mtv(w,sub=None):
    y=np.empty(nq)
    if sub is None: C.spmv(ctypes.c_int64(nq),P(tp),P(tx),P(tv),P(w),P(y)); return y
    C.spmv(ctypes.c_int64(nq),P(sub['tp']),P(sub['tx']),P(sub['tv']),P(w),P(y)); return y
def teil(rows):
    S=MS[rows]; T=S.T.tocsr(); return dict(rows=rows,n=len(rows),ip=S.indptr.astype(np.int64),ix=S.indices.astype(np.int32),v=S.data.astype(np.float32),tp=T.indptr.astype(np.int64),tx=T.indices.astype(np.int32),tv=T.data.astype(np.float32))
def raenge(s):
    a,b,d=[int(x) for x in s.split(',')]; return [a if t['t'][:2]==(3,2) else b if t['t'][:2]==(1,4) else d for t in bl]
def umrang(R,rk0,rk1,rng,sig=0.0):
    """Rang je Block aendern: Hauptachsen behalten, Rest mit kleinem Rauschen"""
    out=[]; o=0
    for t,(N_,r0,r1) in enumerate(zip(n,rk0,rk1)):
        A=R[o:o+N_*r0].reshape(N_,r0); o+=N_*r0; U,S,_=np.linalg.svd(A,full_matrices=False); A=U*S
        if r1<=A.shape[1]: A=A[:,:r1]
        else: A=np.concatenate([A,sig*rng.standard_normal((N_,r1-A.shape[1]))],1)
        out.append(A.ravel())
    return np.concatenate(out)
