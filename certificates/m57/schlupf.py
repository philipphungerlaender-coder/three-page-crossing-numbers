"""Schlupf delta(s,s') der Ungleichung in Fall 2 fuer m = 5 und 7: Nullstellen (exakt modulo zweier Primzahlen) und Groesse (Gleitkomma)."""
import numpy as np, itertools, re, os, sys, time, pickle
from fractions import Fraction
from grund import *
P1,P2=2147483629,2147483587
def felder(x,w,k):
    assert x>>(w*k)==0
    raw=x.to_bytes((w*k+7)//8+8,"little"); return [(int.from_bytes(raw[(w*i)//8:(w*i)//8+8+w//8+1],"little")>>((w*i)%8))&((1<<w)-1) for i in range(k)]
def lade2(m,D=os.environ.get("LEANORDNER","../../BookCrossing")):
    D=f"{D}/K{m}"; NUM,DEN={5:(71,114),7:(1581,982)}[m]
    text=open(f"{D}/Data2.lean",encoding="utf-8").read()
    M,lam=map(int,re.search(r"def C2 : Cert := ⟨%d, \d+, (\d+), (\d+), Lt2, \[\]⟩"%m,text).groups())
    parts=re.findall(r"Lt2_\d+",re.search(r"def Lt2 : List Fn := (.*)",text).group(1)); funs=[]
    for part in parts:
        t=open(f"{D}/{part.replace('Lt2_','Data2_')}.lean",encoding="utf-8").read(); block=re.search(r"def "+part+r" : List Fn := \[\n(.*?)\]\n(?=def|end|/--)",t,re.S).group(1)
        for line in block.split("\n"):
            e,v=map(int,re.match(r"\s*⟨(\d+), (\d+), fun",line).groups())
            vals=[y-2**v for x in re.findall(r"0x[0-9a-f]+",line) for y in felder(int(x,16),v+1,2**m)]
            assert len(vals) in (m*2**m,3*m*2**m); funs.append((e,vals if len(vals)==3*m*2**m else vals*3))
    return NUM,DEN,M,lam,funs,text
class Fall2:
    def __init__(s,m):
        s.m=m; s.T=T=Typen(m); s.NUM,s.DEN,s.M,s.lam,funs,text=lade2(m); K=T.K
        s.tau=(0,T.NR[(0,0,1,1,2)]) if m==5 else (2,T.NR[(2,0,0,1,1,1,2)])
        g0,a0=s.tau; s.CT=np.stack([(T.C(g,g0,None,[a0])[:,0] if g<=g0 else T.C(g0,g,[a0],None)[0]) for g in range(m)])
        s.SELF=np.stack([np.array([((T.F==p).sum(1)*((T.F==p).sum(1)-1)//2) for p in range(3)]).sum(0)]*m)
        s.ok=2*s.CT<=s.SELF+s.SELF[g0][a0]; s.idx=[(g,int(a)) for g in range(m) for a in np.nonzero(s.ok[g])[0]]; s.G=np.array([x[0] for x in s.idx]); s.A=np.array([x[1] for x in s.idx]); N=len(s.idx)
        # Multiplikator u
        S2=re.search(r"def S2 : (?:Side|Wide) := ⟨(\d+), fun g => \[(.*?)\]\.getD g 0, (\d+), (\d+), (\d+), (\d+), (\d+)",text,re.S)
        if S2 is None: raise SystemExit("S2 nicht gelesen: "+text[text.index("def S2"):][:200]+" ... "+text[-400:])
        w,nums,kap,den,num,u0,selfT=S2.groups(); w,kap,u0=int(w),int(kap),int(u0); s.kap,s.u0=kap,u0; assert (int(num),int(den))==(s.NUM,s.DEN),(num,den)
        CODE=(T.F*3**np.arange(m)).sum(1); extra=int(os.environ.get("EXTRA","10")); dig=[np.array([y%2**w-u0 for y in felder(int(x,16),w+extra,K)],dtype=object)[CODE] for x in nums.split(", ")]
        s.U=np.array([dig[g][a] for g,a in s.idx],dtype=object); s.V=np.array([s.DEN*int(s.CT[g,a])-s.NUM for g,a in s.idx],dtype=object)
        assert s.M==kap*s.DEN*2*u0,(s.M,kap*s.DEN*2*u0)
        # W_k(s) = Summe ueber die Seiten
        s.e=[e for e,_ in funs]; s.funs=funs
        S=T.SETS; pos=[p*m*2**m+s.G*2**m+S[p][s.A] for p in range(3)]
        W=np.zeros((len(funs),N),dtype=object)
        for k,(e,v) in enumerate(funs):
            v=np.array(v,dtype=object); W[k]=v[pos[0]]+v[pos[1]]+v[pos[2]]
        s.W=W; s.N=N
    def Cmat(s,I,J):
        T=s.T; out=np.zeros((len(I),len(J)),dtype=np.int64); I=np.array(I); J=np.array(J)
        for g in range(s.m):
            a=np.nonzero(s.G[I]==g)[0]
            for h in range(s.m):
                b=np.nonzero(s.G[J]==h)[0]
                if len(a) and len(b): out[np.ix_(a,b)]=T.C(g,h,s.A[I[a]],s.A[J[b]]) if g<=h else T.C(h,g,s.A[J[b]],s.A[I[a]]).T
        return out
    def schlupf(s,I,J):
        """(Kompatibilitaet, delta/M in Gleitkomma, delta==0 modulo P1 und P2)"""
        I=np.array(I); J=np.array(J); C=s.Cmat(I,J); comp=2*C<=s.SELF[s.G[I],s.A[I]][:,None]+s.SELF[s.G[J],s.A[J]][None,:]; null=np.ones(C.shape,dtype=bool)
        for P in (P1,P2):
            r=lambda x: np.array([int(y)%P for y in x],dtype=np.int64)
            Ui,Vi,Uj,Vj=r(s.U[I]),r(s.V[I]),r(s.U[J]),r(s.V[J]); L=(2*s.u0*(s.DEN*C-s.NUM))%P
            L=(L+(Vi[:,None]*Uj[None,:])%P+(Ui[:,None]*Vj[None,:])%P)%P; L=(L*(s.kap%P))%P
            Q=np.zeros_like(C); 
            for k in range(len(s.e)):
                x=r(s.W[k][I]); y=(r(s.W[k][J])*(s.e[k]%P))%P; Q=(Q+(x[:,None]*y[None,:])%P)%P
            null&=((L-Q)%P==0)
        fU=np.array([float(Fraction(int(x),s.u0)) for x in s.U]); fV=np.array([float(Fraction(int(x),s.DEN)) for x in s.V])
        fW=np.array([[float(Fraction(int(x)*1,1)) for x in row] for row in s.W]) if not hasattr(s,"fW") else s.fW; s.fW=fW
        fe=np.array([float(Fraction(e,s.M)) for e in s.e]); Qf=(fW[:,I]*fe[:,None]).T@fW[:,J]
        d=C-s.NUM/s.DEN+(fV[I][:,None]*fU[J][None,:]+fU[I][:,None]*fV[J][None,:])/2-Qf
        return comp,d,null,C
if __name__=="__main__":
    m=int(sys.argv[1]); t=time.time(); F=Fall2(m); print("Typen",F.N,"Funktionen",len(F.e),time.time()-t,flush=True); pickle.dump(F,open(f"fall2_{m}.pkl","wb"))
