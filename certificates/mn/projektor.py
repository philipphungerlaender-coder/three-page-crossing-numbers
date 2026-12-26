"""Projektion auf Funktionen, deren Summe ueber die Flaggen der KPS-Zeichnung verschwindet."""
import os,pickle
from nlf import *
from objekt import kernvektoren,raum
def projektor(datei='U0.pkl'):
    if os.path.exists(datei): return pickle.load(open(datei,'rb'))
    L=[]
    for t,b in enumerate(bl):
        U0,_=raum(kernvektoren(b['typ'],b['flaggen'],b['t']),b['n']); L.append(U0)
    pickle.dump(L,open(datei,'wb')); return L
class Proj:
    def __init__(s,op,U0): s.op=op; s.U=[(t,u) for t,u in enumerate(U0) if u.shape[1]]
    def __call__(s,R):
        R=R.copy()
        for t,u in s.U:
            a=s.op.oR[t]; m=n[t]*s.op.r[t]; A=R[a:a+m].reshape(n[t],s.op.r[t]); R[a:a+m]=(A-u@(u.T@A)).ravel()
        return R
