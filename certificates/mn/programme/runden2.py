"""Rest der Gleichungen durch kleine ganzzahlige Aenderungen der Hauptzeilen verkleinern. Aufruf: rund1.pkl ausgabe grenze runden"""
import pickle,sys,time,ctypes,numpy as np
from aufbau import *
def felder(F,kb):
    ptr0=np.concatenate([[0],np.cumsum(kb)])[:-1]; P_=[];K_=[];Q_=[];C_=[]
    for b,(z,p,q,s) in enumerate(F):
        m=p!=q; P_.append(ptr0[b]+np.concatenate([p,q[m]])); K_.append(np.concatenate([z,z[m]])); Q_.append(np.concatenate([q,p[m]])); C_.append(np.concatenate([s,s[m]]))
    P_=np.concatenate(P_);K_=np.concatenate(K_);Q_=np.concatenate(Q_);C_=np.concatenate(C_); o=np.lexsort((Q_,K_,P_)); P_,K_,Q_,C_=P_[o],K_[o],Q_[o],C_[o]; ptr=np.searchsorted(P_,np.arange(sum(kb)+1)); return ptr0.astype(np.int64),ptr.astype(np.int64),K_.astype(np.int32),Q_.astype(np.int32),C_.astype(np.int64)
def rest_genau(F,v,rhs):
    r=np.array([int(x) for x in rhs],dtype=object)
    for (z,p,q,s),y in zip(F,v): W=(y.astype(object)[np.concatenate([p,q])] if False else None); w=np.einsum('ij,ij->i',y[p],y[q]); np.add.at(r,z,-(s.astype(object)*w.astype(object)))
    return r
if __name__=="__main__":
    d=pickle.load(open(sys.argv[1],'rb')); fu=pickle.load(open('funktionale.pkl','rb')); F=fu['F']; c18=fu['c18']; A=d['A']; v=d['v']; kb=[len(x) for x in v]; rb=[x.shape[1] for x in v]; ptr0,ptr,K,Q,C=felder(F,kb); ov=np.concatenate([[0],np.cumsum([a*b for a,b in zip(kb,rb)])])[:-1].astype(np.int64); V=np.concatenate([x.ravel() for x in v]).astype(np.int64); DV=np.zeros_like(V); g=pickle.load(open('schaelen.pkl','rb'))['g']; w=1.0/g.astype(float)**2; rhs=[4*A*(int(c)-2) for c in c18]; r=np.array([int(x) for x in rest_genau(F,v,rhs)],np.int64); L=ctypes.CDLL(os.path.join(HIER,'abstieg.so')); L.abstieg.restype=ctypes.c_double; t0=time.time(); print('Start max',np.abs(r).max(),'rms',np.sqrt((r.astype(float)**2).mean()))
    kb_=np.array(kb,np.int64); rb_=np.array(rb,np.int64)
    for s in range(int(sys.argv[4])):
        f=L.abstieg(I64(len(v)),P(kb_),P(rb_),P(ov),P(V),P(DV),P(ptr0),P(ptr),P(K),P(Q),P(C),P(w),I64(len(r)),P(r),I64(int(sys.argv[3])),I64(5),I64(s)); 
        if s%5==0 or s==int(sys.argv[4])-1: print(f'{time.time()-t0:.0f}s Durchgang {5*(s+1)} max {np.abs(r).max()} rms {np.sqrt((r.astype(float)**2).mean()):.1f} geaendert {(DV!=0).sum()} groesste Aenderung {np.abs(DV).max()} Reste gleich 0: {(r==0).sum()}',flush=True)
    vn=[V[o:o+a*b].reshape(a,b).copy() for o,a,b in zip(ov,kb,rb)]; rr=rest_genau(F,vn,rhs); assert all(int(a)==int(b) for a,b in zip(r,rr)); pickle.dump(dict(v=vn,A=A,rest=rr),open(sys.argv[2],'wb'))
