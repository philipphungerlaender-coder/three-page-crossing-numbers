"""Hauptzeilen runden und den Rest durch kleine Aenderungen verkleinern, mit fester Basis BAS auf den Zentren. Aufruf: loesung.npz A BAS ausgabe.pkl grenze durchgaenge KS ; Zusatzterm -KS*(3E-1)(3E'-1) je Benennung, KS=A*kappa/18"""
import pickle,sys,time,ctypes,numpy as np
from aufbau import *
from runden1 import lade
from runden2 import felder,rest_genau
from exakt import Exakt
D=Daten(); A=int(float(sys.argv[2])); BAS=int(float(sys.argv[3])); E=Exakt(); S=E.S; nichtfrei={(x[1],x[2]) for x in S if x[2]==x[3]}; Zn={(S[j][1],c) for j in E.J for c in S[j][2:4] if (S[j][1],c) in nichtfrei}
R=lade(D,sys.argv[1]); GB=pickle.load(open('gitter.pkl','rb')); fu=pickle.load(open('funktionale.pkl','rb')); F=fu['F']; c18=fu['c18']; nT=len(c18); KS=int(sys.argv[7]); IK=np.load('g324.npy'); TT=fu['T']; rhs=[4*A*(int(c)-2)-4*KS*int(IK[t]) for c,t in zip(c18,TT)]
for b,(z,p,q,s) in enumerate(F):
    m=(p==q)&np.isin(p,[x for bb,x in Zn if bb==b])
    for k,a in zip(z[m],s[m]): rhs[k]-=BAS*int(a)
v=[]; mx=0
for b in range(D.nb):
    U,S_,_=np.linalg.svd(R[b],full_matrices=False); u=U*S_*np.sqrt(72*A*D.bl[b]['sc']); B=GB[b].astype(float); y=np.linalg.lstsq(B,u,rcond=None)[0]; assert np.abs(B@y-u).max()<1e-3*max(1,np.abs(u).max()); y0=np.rint(y).astype(np.int64); mx=max(mx,np.abs(GB[b]@y0).max()); v.append(y0)
r=np.array([int(x) for x in rest_genau(F,v,rhs)],np.int64); print('groesster Eintrag',mx,'Rest nach Runden max',np.abs(r).max(),'rms',np.sqrt((r.astype(float)**2).mean()))
kb=[len(x) for x in v]; rb=[x.shape[1] for x in v]; ptr0,ptr,K,Q,C=felder(F,kb); ov=np.concatenate([[0],np.cumsum([a*b for a,b in zip(kb,rb)])])[:-1].astype(np.int64); V=np.concatenate([x.ravel() for x in v]).astype(np.int64); DV=np.zeros_like(V); w=1.0/E.g.astype(float)**2; L=ctypes.CDLL(os.path.join(HIER,'abstieg.so')); L.abstieg.restype=ctypes.c_double; kb_=np.array(kb,np.int64); rb_=np.array(rb,np.int64); t0=time.time()
for s in range(int(sys.argv[6])): L.abstieg(I64(len(v)),P(kb_),P(rb_),P(ov),P(V),P(DV),P(ptr0),P(ptr),P(K),P(Q),P(C),P(w),I64(nT),P(r),I64(int(sys.argv[5])),I64(5),I64(s))
vn=[V[o:o+a*b].reshape(a,b).copy() for o,a,b in zip(ov,kb,rb)]; rr=rest_genau(F,vn,rhs); assert all(int(a)==int(b) for a,b in zip(r,rr)); print(f'nach {time.time()-t0:.0f}s Rest max',np.abs(r).max(),'rms',np.sqrt((r.astype(float)**2).mean()),'groesster Eintrag',max(np.abs(GB[b]@vn[b]).max() for b in range(D.nb))); pickle.dump(dict(v=vn,A=A,rest=rr,BAS=BAS,zentren=Zn,KS=KS),open(sys.argv[4],'wb'))
