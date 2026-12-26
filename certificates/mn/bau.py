"""Konfigurationen und Matrizen der Flaggenalgebra fuer 3 + 4 Knoten auf drei Seiten. Schreibt m34.npz und b34.pkl (rund 3 Minuten, 400 MB)."""
import sys,time,pickle,numpy as np
from loeser import *
t0=time.time()
L=Loeser(3,4,3,[(3,2,0,1),(1,4,1,0),(1,2,1,1)])
M=L.M0; Mt=M.T.tocsr()
np.savez('m34.npz',ip=M.indptr.astype(np.int64),ix=M.indices.astype(np.int32),v=M.data.astype(np.float32),tp=Mt.indptr.astype(np.int64),tx=Mt.indices.astype(np.int32),tv=Mt.data.astype(np.float32),c=L.c0)
S=L.S
bl=[dict(typ=b['typ'],t=b['t'],n=b['n'],off=b['off'],L=b['L'],sc=b['sc'],flaggen=b['flaggen']) for b in L.bl]
konf=[(w,pa,pb,D) for (w,pa,pb,D) in S.konf]
pickle.dump(dict(bl=bl,konf=konf,off=S.off,N=S.N),open('b34.pkl','wb'))
print('fertig',time.time()-t0,'nnz',M.nnz,[ (w,D.shape[2]) for (w,pa,pb,D) in S.konf])
