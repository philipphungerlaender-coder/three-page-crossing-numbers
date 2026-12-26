"""Exakte Abstaende aller Konfigurationen: 144-fache Summe = 72*A*(Kreuzungsdichte - 1/9) - 4*cK*g324 - Quadrate, in ganzen Zahlen. Aufruf: zert.pkl ausgabe.npy [cK]"""
import sys,pickle,numpy as np
from aufbau import *
D=Daten(); z=pickle.load(open(sys.argv[1],'rb')); A=int(z['A']); cK=int(sys.argv[3]) if len(sys.argv)>3 else 0
sc=np.array([b['sc'] for b in D.bl]); G=np.zeros(D.nq,np.int64)
for b in range(D.nb):
    X=np.vstack([z['haupt'][b],z['korr'][b]]).astype(np.int64); Y=X.T@X; a,e=D.off[b],D.off[b+1]; G[a:e]=Y[D.I[a:e],D.J[a:e]]
cnt=np.rint(D.v.astype(np.float64)/sc[D.blk[D.ix]]*np.where(D.I[D.ix]==D.J[D.ix],1.0,np.sqrt(2))).astype(np.int64); tot=np.add.reduceat(cnt*G[D.ix],D.ip[:-1])
c18=np.rint(18*D.c).astype(np.int64); s=4*A*(c18-2)-tot
if cK: s-=4*cK*np.load('g324.npy')
T=np.load('T1.npy'); m=np.ones(D.N,bool); m[T]=False; print('Gleichungen genau',(s[T]==0).all(),'kleinster uebriger Abstand',s[m].min(),'relativ zu 72 A',s[m].min()/(72*A)); np.save(sys.argv[2],s)
