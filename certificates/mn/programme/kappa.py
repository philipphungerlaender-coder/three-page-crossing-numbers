"""Zusatzterm: 324*g(k) = Summe ueber geordnete Paare (a,a') und Paare {p,q} mit Rest {r,s} von (3[Seite(a,p)=Seite(a,q)]-1)(3[Seite(a',r)=Seite(a',s)]-1), je Konfiguration"""
import pickle,itertools,numpy as np
def g324(B):
    out=[]
    for w,pa,pb,D in B['konf']:
        D=D.astype(np.int64); k=D.shape[2]; s=np.zeros(k,np.int64)
        for a,a2 in itertools.permutations(range(3),2):
            for p,q in itertools.combinations(range(4),2):
                r,t=[x for x in range(4) if x not in (p,q)]
                s+=(3*(D[a,p]==D[a,q])-1)*(3*(D[a2,r]==D[a2,t])-1)
        out.append(s)
    return np.concatenate(out)
if __name__=="__main__":
    B=pickle.load(open('b34.pkl','rb')); g=g324(B); np.save('g324.npy',g); print('324 g: min',g.min(),'max',g.max(),'Werte',np.unique(g)); T=np.load('T1.npy'); print('auf T1',np.unique(g[T],return_counts=True))
