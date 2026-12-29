"""Grundlagen fuer die Zertifikate je Laenge (4 bis 15 Typen): Kreuzungszahlen, Loeser fuer Mengen von Typen (mset.cpp) und das ganzzahlige Zertifikat auf allen Typen"""
import ctypes, os, pickle, sys, time
import numpy as np
ORT = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(ORT, "..", "listen"))
from zert import *
VV = {4: 4, 5: 11, 6: 20, 7: 32, 8: 46, 9: 62, 10: 80, 11: 101, 12: 124, 13: 150, 14: 178, 15: 209}      # Kreuzungszahlen; gesucht sind Beweise fuer mehr als VV[n] - 1
_l = ctypes.CDLL(os.path.join(ORT, "mset.so")); _p = lambda a: a.ctypes.data_as(ctypes.c_void_p)
def msolve(L, ns, rang, ziel=0.02, zeit=100, z=None, seed=0, rand=2e-4, gut=5e-5, laut=1, C=None, vs=None, geduld=0, C0=None):
    """Zertifikat fuer Listen aus der Menge L und alle Laengen in ns (C0: Kreuzungen mit einer festen Wurzel, dann n - 1 Typen aus L); z = (U, u0) als Start"""
    N = len(L); C = cm(L, L).astype(np.uint8) if C is None else C; n1 = np.array(ns, float) - (0 if C0 is None else 1); v = np.array([VV[n] - 1 + ziel for n in ns], float) if vs is None else np.array(vs, float); warm = z is not None
    if z is None: g = np.random.default_rng(seed); z = (g.normal(size=(N, rang)) * 0.5, np.zeros((len(ns), rang)))
    x = np.concatenate([np.asarray(z[0], float).ravel(), np.asarray(z[1], float).ravel()]).copy(); mi = np.zeros(len(ns)); C = np.ascontiguousarray(C)
    ok = _l.msolve(N, rang, len(ns), _p(n1), _p(v), _p(C), None if C0 is None else _p(np.ascontiguousarray(C0, dtype=np.float64)), _p(x), ctypes.c_double(rand), ctypes.c_double(gut), ctypes.c_double(zeit), int(warm), laut, _p(mi), int(geduld)); return bool(ok), (x[:N * rang].reshape(N, rang), x[N * rang:].reshape(len(ns), rang)), mi
def fc_ganz(datei, n, bits=13, w=12):
    """ganze Zahlen des Zertifikats auf allen Typen und die Schlupftabelle a (M c - P - mu Om) - q - q - a l0 (Zeilen: Bahnen, Spalten: Typen)"""
    e=pickle.load(open(datei,"rb")); V,M,mu,u,qt,ix,X=runde(e,bits=bits,w=w); al=np.arange(n3); a=2*(n-1); S=np.empty((m,NR,n3),np.int64); QS=u*(qt[:,None]+qt[ORB][None])
    for d in range(m):
        P=X@V[BILDER[:,d*n3+al]].transpose(1,0,2).reshape(n3,-1).T; assert np.abs(P).max()<2**52
        S[d]=a*(np.stack([M*kost(d,np.full(n3,r),al).astype(np.int64)-mu*omega(d,np.full(n3,r),al) for r in REPS])-np.rint(P).astype(np.int64))-QS
    l0=int(S.min())//a; S=(S-a*l0).transpose(1,0,2).reshape(NR,NT); B=VV[n]-1; W=2*a*M*B-a*l0*(n*n-n); assert W>=0; l1=l0+W//(n*a)+1; l2=l0+W//(n*(n-1)*a)+1
    print("n %d Schranke %.3f, E %.3f, W %.3f"%(n,l0*n*(n-1)/2/M,l0*n*(n-1)/2/M-7/6*n*(n-3),W/(2*a*M)),flush=True)
    return dict(V=V.astype(np.int32),bits=bits,w=w,M=M,mu=mu,u=u,qt=qt,n=n,B=B,a=a,l0=l0,l1=l1,l2=l2,W=W,th=a*(l1-l0),tot=a*(l2-l0)),S
