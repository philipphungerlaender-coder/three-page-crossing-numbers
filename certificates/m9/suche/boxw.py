"""Clusterterm mit groesseren Kaesten: Teil X* (alle in Luecke 0) aus Datei, Y* = rho X*, Z* = rho^2 X*, 18 Kaesten durch Drehung und Vertauschung der Seiten."""
import numpy as np, itertools
m,n3=9,19683; dig=(np.arange(n3)[:,None]//3**np.arange(m))%3; pot=3**np.arange(m)
PERM=[np.array(p) for p in itertools.permutations(range(3))]
SIG=np.array([2,0,1])                                   # 0->2, 1->0, 2->1
bild=lambda p,f: p[dig[f]]@pot
def lade(datei): return np.array([[int(a) for a in z.split()[:2]] for z in open(datei)])
class Kasten:
    def __init__(s,X):
        """X: Liste von Folgen in Luecke 0. teil[k][f] = Gewicht der Folge f als Typ in Luecke g fuer den Kasten mit Seitentausch k (relativ zu g)"""
        X=np.asarray(X); s.X=X
        # Kasten K(g0,p): Teile (g0, p X), (g0+3, p sig X), (g0+6, p sig^2 X), g0 in 0..8, p in S3. K(g0+3, p sig) = K(g0, p) zyklisch
        s.mit=np.zeros((6,n3),bool)
        for k,p in enumerate(PERM): s.mit[k,bild(p,X)]=True
        s.vk=np.array([[next(k for k,q in enumerate(PERM) if (q==p[np.array([0,1,2])] if j==0 else q==(p[SIG] if j==1 else p[SIG[SIG]])).all()) for j in range(3)] for p in PERM])
    def paar(s,d,fs,ft):
        """+ Zahl der Kaesten, in denen s = (0,fs) und t = (d,ft) im selben Teil liegen, - Zahl der Kaesten mit verschiedenen Teilen (d = 0,3,6)"""
        d=np.asarray(d)%9; o=np.zeros(len(d),int)
        for j,dd in enumerate((0,3,6)):
            q=d==dd
            if not q.any(): continue
            for k in range(6): o[q]+=(1 if j==0 else -1)*(s.mit[k,fs[q]]&s.mit[s.vk[k,j],ft[q]])
        return o
