"""Beitrag der festen Basis BAS * Summe b_p b_p^T (nichtfreie Koordinaten, die in den ausgewaehlten Spalten vorkommen) zu allen Ungleichungen, in Einheiten von c. Aufruf: BAS A ausgabe.npy"""
import sys,pickle,numpy as np
from aufbau import *
from exakt import Exakt
BAS=int(float(sys.argv[1])); A=int(float(sys.argv[2])); D=Daten(); E=Exakt(); S=E.S; GB=pickle.load(open('gitter.pkl','rb')); nichtfrei={(x[1],x[2]) for x in S if x[2]==x[3]}; Zn={(S[j][1],c) for j in E.J for c in S[j][2:4] if (S[j][1],c) in nichtfrei}
sc=np.array([b['sc'] for b in D.bl]); G=np.zeros(D.nq,np.int64)
for b in range(D.nb):
    ps=[p for bb,p in Zn if bb==b]
    if ps: Y=GB[b][:,ps]@GB[b][:,ps].T; a,e=D.off[b],D.off[b+1]; G[a:e]=Y[D.I[a:e],D.J[a:e]]
cnt=np.rint(D.v.astype(np.float64)/sc[D.blk[D.ix]]*np.where(D.I[D.ix]==D.J[D.ix],1.0,np.sqrt(2))).astype(np.int64); tot=np.add.reduceat(cnt*G[D.ix],D.ip[:-1]); np.save(sys.argv[3],tot*(BAS/(72*A))); print('Zentren',len(Zn),'Beitrag max',tot.max()*BAS/(72*A),'min',tot.min())
