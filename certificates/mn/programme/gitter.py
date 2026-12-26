"""Ganzzahlige Basis von U_b^senkrecht (Gitter der ganzzahligen Vektoren, auf denen die erzwungenen Kernvektoren verschwinden). Schreibt gitter.pkl"""
import sys,time,pickle,numpy as np,collections
from seite3 import *
import flint
P=2**31-1
def erzeuger(kv,n):
    """ganzzahlige Erzeuger wie in raum3, ohne Wiederholung"""
    S=set()
    def rein(v):
        nz=np.nonzero(v)[0]
        if len(nz): 
            t=tuple((int(i),int(v[i])) for i in nz)
            if t[0][1]<0: t=tuple((i,-x) for i,x in t)
            S.add(t)
    for art,x in kv:
        if art=='E':
            v=np.zeros(n,int)
            for L in x: v[L[0]]+=1
            rein(v)
            for L in x:
                for j in L[1:]: w=np.zeros(n,int); w[L[0]]-=1; w[j]+=1; rein(w)
        else:
            gA=len(x); gB=len(x[0][0]); g0=[0]*gA
            def vek(ia_,ib_):
                v=np.zeros(n,int)
                for g in range(gA):
                    for h in range(gB): v[x[g][ia_[g]][h][ib_[h]]]+=1
                return v
            b0=[0]*gB; grund=vek(g0,b0); rein(grund)
            for g in range(gA):
                for i in range(len(x[g])):
                    ia_=list(g0); ia_[g]=i
                    if i: rein(vek(ia_,b0)-grund)
                    for h in range(gB):
                        for j in range(1,len(x[g][0][h])):
                            ib_=list(b0); ib_[h]=j
                            if i==0 and g>0: continue
                            rein(vek(ia_,ib_)-vek(ia_,b0)-(vek(g0,ib_)-grund if i else 0))
    return S
if __name__=="__main__":
    B=pickle.load(open('b34.pkl','rb')); out=[]; t0=time.time(); U3=pickle.load(open('U3.pkl','rb'))
    for nr,b in enumerate(B['bl']):
        n=b['n']; S=sorted(erzeuger(kernvektoren3(b['typ'],b['flaggen'],b['t']),n),key=len); ber=sorted({i for t in S for i,_ in t}); k=len(ber); idx={i:j for j,i in enumerate(ber)}
        if k:
            M=flint.fmpz_mat(len(S),k)
            for r,t in enumerate(S):
                for i,x in t: M[r,idx[i]]=x
            R,rk=M.rref()[0:2] if False else (None,M.rank())
        else: rk=0
        assert rk==U3[nr].shape[1],(nr,rk,U3[nr].shape)
        out.append(dict(n=n,S=S,ber=ber,rang=rk))
        if nr%20==0 or n>200: print(nr,b['t'],'n',n,'Erzeuger',len(S),'beruehrte Stellen',k,'Rang',rk,'Dimension Komplement',n-rk,f'{time.time()-t0:.0f}s',flush=True)
    pickle.dump(out,open('erzeuger.pkl','wb'))
