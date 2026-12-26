"""Hauptzeilen runden: V (Loesung aus nlp5) -> ganzzahlige Gitterkoordinaten v je Block (k_b x r). Prueft u = B v und den Rest der Gleichungen."""
import pickle,sys,numpy as np,scipy.sparse as sp
from aufbau import *
def lade(D,datei):
    y=np.load(datei); rk=[int(x) for x in y['rk']]; R=[]; o=0
    for n,r in zip(D.n,rk): R.append(y['R'][o:o+n*r].reshape(n,r).copy()); o+=n*r
    return R
if __name__=="__main__":
    D=Daten(); A=int(float(sys.argv[2])); R=lade(D,sys.argv[1]); GB=pickle.load(open('gitter.pkl','rb')); fu=pickle.load(open('funktionale.pkl','rb')); F=fu['F']; c18=fu['c18']; nT=len(c18); rhs=4*A*(18*0+c18-2).astype(object); mx=0; v=[]; rest=np.array([int(x) for x in rhs],dtype=object); real=np.zeros(nT)
    for b in range(D.nb):
        sc=D.bl[b]['sc']; U,S,_=np.linalg.svd(R[b],full_matrices=False); u=U*S*np.sqrt(72*A*sc); B=GB[b].astype(float); y=np.linalg.lstsq(B,u,rcond=None)[0]; e=np.abs(B@y-u).max(); y0=np.rint(y).astype(np.int64); ui=GB[b]@y0; mx=max(mx,np.abs(ui).max()); v.append(y0); assert e<1e-3*max(1,np.abs(u).max()),(b,e)
        z,p,q,s=F[b]; W=y0@y0.T; Wr=y@y.T; np.add.at(rest,z,-(s.astype(object)*W[p,q].astype(object))); np.add.at(real,z,s*Wr[p,q])
    r=np.array([int(x) for x in rest]); print('groesster Eintrag',mx,'Rest der Gleichungen nach Runden: max',np.abs(r).max(),'rms',np.sqrt((r.astype(float)**2).mean()),'vor dem Runden',np.abs(real-rhs.astype(float)).max()); pickle.dump(dict(v=v,A=A,rest=r),open(sys.argv[3],'wb'))
