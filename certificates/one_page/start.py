"""Macht aus einem fertigen Zertifikat (Data<k>.lean) einen Startwert fuer loese.cpp, auch fuer eine andere Seitenzahl.
Aufruf: python3 start.py Data<k>.lean start.bin [k_neu]

Die Gewichte beginnen bei 0. loese.cpp verlangt bei Mustern, die unter der Spiegelung in sich uebergehen, abwechselnd gerade und ungerade Zeilen, deshalb die Zerlegung der Quadrate in zwei Teile."""
import sys,numpy as np
from pruefe_eine_seite import read,products
from tafeln import Typ,woerter,aut
R=32; k,A,B,E,dd,weights,rows=read(sys.argv[1]); neu=int(sys.argv[3]) if len(sys.argv)>3 else k; Q=products(rows)*(neu**3/(144*A))   # Massstab von loese.cpp: s^2 = 144 A / k^3
sp=Typ(4,4,2,2,1,1).spiegel(); F=np.zeros((2,16,640,R)); eps=np.array([-1 if s%2 else 1 for s in range(R)]); fertig=set()
for t in range(2):
    for r in range(16):
        if (t,r) in fertig: continue
        M=Q[t,r]; t2,rm,zm=sp[t]; r2=int(rm[r])
        if (t2,r2)==(t,r):
            for vz in (1,-1): N=(M+vz*M[:,zm])/2; e,U=np.linalg.eigh((N+N.T)/2); e,U=e[::-1],U[:,::-1]; F[t,r][:,eps==vz]=U[:,:R//2]*np.sqrt(np.maximum(e[:R//2],0))
        else: e,U=np.linalg.eigh(M); e,U=e[::-1],U[:,::-1]; F[t,r]=U[:,:R]*np.sqrt(np.maximum(e[:R],0)); F[t2,r2][zm]=F[t,r]*eps
        fertig|={(t,r),(t2,r2)}
nu=sum(len(set(min(e[i] for e in aut(4,4,w)) for i in range(16))) for w in woerter(4,4))
np.concatenate([np.array([neu,R,0,1],np.float32),F.reshape(-1).astype(np.float32),np.zeros(nu,np.float32)]).tofile(sys.argv[2]); print(f"k = {k} -> {neu}, {F.size+nu} Zahlen")
