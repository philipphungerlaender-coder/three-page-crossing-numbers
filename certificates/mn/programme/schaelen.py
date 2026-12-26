"""Dreiecksform durch Schaelen: Spalte F_pq mit genau einem Eintrag (+-1 nach Kuerzen) in den offenen Zeilen."""
import pickle,sys,time,numpy as np,collections
from aufbau import *
f=pickle.load(open('funktionale.pkl','rb')); F=f['F']; D=Daten(); nT=len(f['T']); typ=[x['t'][:2] for x in D.bl]; g=np.zeros(nT,np.int64)
for z,p,r,s in F: np.gcd.at(g,z,s)
S=[]                                    # Spalten: (Stufe, Block, p, q, zeilen, werte)
for q in range(D.nb):
    z,p,r,s=F[q]; H=collections.defaultdict(list)
    for a,b,c,d in zip(z.tolist(),p.tolist(),r.tolist(),s.tolist()): H[(b,c)].append((a,d//int(g[a])))
    for (b,c),v in H.items(): S.append(({(3,2):0,(1,4):1,(1,2):2}[typ[q]],q,b,c,[a for a,_ in v],[d for _,d in v]))
print('Spalten',len(S),'mit einem Eintrag',sum(len(x[4])==1 for x in S)); print('Eintraege je Spalte je Stufe',[np.bincount([min(len(x[4]),12) for x in S if x[0]==st]) for st in (0,1,2)])
zu=[[] for _ in range(nT)]
for j,x in enumerate(S):
    for a,d in zip(x[4],x[5]): zu[a].append((j,d))
offen=np.ones(nT,bool); anz=np.array([len(x[4]) for x in S]); import heapq
heap=[]; 
def pruef(j):
    if anz[j]==1:
        for a,d in zip(S[j][4],S[j][5]):
            if offen[a]:
                if abs(d)==1: heapq.heappush(heap,(S[j][0],S[j][2]==S[j][3],j,a,d))
                return
for j in range(len(S)): pruef(j)
piv=[]
while heap:
    st,di,j,a,d=heapq.heappop(heap)
    if not offen[a]: continue
    offen[a]=False; piv.append((a,j,d))
    for jj,_ in zu[a]:
        anz[jj]-=1; pruef(jj)
print('geschaelt',len(piv),'offen',offen.sum(),'Spalten je Stufe',collections.Counter(S[j][0] for _,j,_ in piv)); 
ro=np.where(offen)[0]; zz=collections.Counter(); 
print('Zeilen ohne Spalten',sum(all(not offen[a] for a in [a]) for a in ro))
ck=collections.Counter(min(int(anz[j]),10) for j in range(len(S)) if anz[j]>0); print('offene Spalten nach Zahl der offenen Eintraege',sorted(ck.items()))
pickle.dump(dict(piv=piv,S=S,g=g,offen=offen),open('schaelen.pkl','wb'))
