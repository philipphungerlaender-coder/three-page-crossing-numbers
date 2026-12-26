"""Exaktes Zertifikat bei 1/9: Hauptzeilen (gerundet) + Korrekturzeilen. Jede nichtfreie Koordinate p wird mit hoechstens vier Zeilen (s_i e_p + Summe t_iq e_q), Summe s_i^2 = E_pp, Summe s_i t_iq = E_pq genau erledigt.
Aufruf: rund2.pkl basis ausgabe.pkl"""
import pickle,sys,time,collections,itertools,math,numpy as np
from aufbau import *
from exakt import Exakt
def quadrate(D,rng,m,versuche=3000):
    """D = Summe von m Quadraten, moeglichst gleich gross, teilerfremd; None, wenn nichts gefunden"""
    best=None; z=math.isqrt(D//m)
    for _ in range(versuche):
        s=[]; r=D; ok=True
        for i in range(m-2):
            a=int(rng.integers(max(1,int(0.6*z)),int(1.3*z)+2))
            if a*a>r: ok=False; break
            s.append(a); r-=a*a
        if not ok: continue
        lo=math.isqrt(r//2); lo=lo if lo*lo*2>=r else lo+1
        for a in range(lo,min(math.isqrt(r),lo+max(3,z//3))+1):
            b2=r-a*a; b=math.isqrt(b2)
            if b*b==b2 and b>0:
                t=s+[a,b]; g=0
                for x in t: g=math.gcd(g,x)
                if g==1:
                    f=max(t)/min(t)
                    if best is None or f<best[0]: best=(f,t)
                    break
        if best and best[0]<1.7: break
    return best[1] if best else None
def vierquadrate(D,rng,teilerfremd=True):
    d=D; 
    while d%4==0: d//=4
    for m in (3,4,5):
        if m==3 and d%8==7: continue
        if teilerfremd and ((m==3 and D%4==0) or (m==4 and D%8==0)): continue
        s=quadrate(D,rng,m)
        if s: return s
    # klein: alle Zerlegungen
    for m in (1,2,3,4,5):
        for t in itertools.combinations_with_replacement(range(math.isqrt(D),0,-1),m):
            if sum(x*x for x in t)==D:
                g=0
                for x in t: g=math.gcd(g,x)
                if g==1 or not teilerfremd: return list(t)
    raise RuntimeError(f'keine Zerlegung {D}')
def tabelle(s,R=None):
    """kleinste ganzzahlige c mit s.c = delta fuer |delta| <= Summe s (speicherschonend: erste Stelle in einer Schleife)"""
    m=len(s); lim=sum(s)+max(s); R=R or {1:400,2:60,3:14,4:7,5:4}.get(m,60); sa=np.array(s,np.int64)
    while True:
        x=np.arange(-R,R+1,dtype=np.int16)
        if m>1: rest=np.stack(np.meshgrid(*([x]*(m-1)),indexing='ij'),-1).reshape(-1,m-1)
        else: rest=np.zeros((1,0),np.int16)
        wr=rest.astype(np.int32)@sa[1:].astype(np.int32) if m>1 else np.zeros(1,np.int32); nr=(rest.astype(np.int32)**2).sum(1); o=np.argsort(nr,kind='stable'); wr=wr[o]; nr=nr[o]; rest=rest[o]
        bn=np.full(2*lim+1,1<<30,np.int64); bc=np.zeros((2*lim+1,m),np.int64)
        for c1 in sorted(range(-R,R+1),key=abs):
            w=wr+c1*int(sa[0])+lim; k=np.where((w>=0)&(w<=2*lim))[0]; u,first=np.unique(w[k],return_index=True); q=k[first]; n=nr[q]+c1*c1; b=n<bn[u]; u=u[b]; q=q[b]; bn[u]=n[b]; bc[u,0]=c1; bc[u,1:]=rest[q]
        if (bn<(1<<30)).all():
            assert (bc@sa==np.arange(-lim,lim+1)).all(); return lim,bc
        R=int(R*1.6)+1
        if (2*R+1)**(m-1)>4*10**6: raise RuntimeError('Tabelle')
if __name__=="__main__":
    t0=time.time(); d=pickle.load(open(sys.argv[1],'rb')); BAS=int(float(sys.argv[2])); A=d['A']; v=d['v']; D=Daten(); E=Exakt(); S=E.S; rng=np.random.default_rng(0); fu=pickle.load(open('funktionale.pkl','rb')); F=fu['F']; GB=pickle.load(open('gitter.pkl','rb'))
    nichtfrei={(x[1],x[2]) for x in S if x[2]==x[3]}; spalte={(x[1],x[2],x[3]):j for j,x in enumerate(S)}
    zentren={(S[j][1],c) for j in E.J for c in S[j][2:4] if (S[j][1],c) in nichtfrei}; print('Zentren',len(zentren)); basis={k:BAS for k in zentren}
    r=[int(a) for a in d['rest']]; assert all(a%int(g)==0 for a,g in zip(r,E.g)); r=[a//int(g) for a,g in zip(r,E.g)]
    assert d['BAS']==BAS and d['zentren']==zentren
    x=E.loese(r); w=np.array([abs(a) for a in x.values()]); print('Loesung: Spalten',len(x),'max',w.max(),'Quantile',np.quantile(w,[.1,.5,.9,.99]),f'{time.time()-t0:.0f}s',flush=True)
    # Zielmatrix je Block (nur Paare mit Funktional und nichtfreie Diagonale)
    ziel=[collections.defaultdict(int) for _ in range(D.nb)]; nachbarn=[collections.defaultdict(set) for _ in range(D.nb)]
    for (b,p,q) in spalte:
        if p!=q: nachbarn[b][p].add(q); nachbarn[b][q].add(p)
    for (b,p) in zentren: ziel[b][(p,p)]+=BAS
    for j,a in x.items(): b,p,q=S[j][1:4]; ziel[b][(p,q)]+=a
    zeilen=[[] for _ in range(D.nb)]; minD=None; anz=collections.Counter()
    for b in range(D.nb):
        Z=ziel[b]; Cn=[p for (bb,p) in zentren if bb==b]; fertig=set(); offen=set(Cn)
        # Reihenfolge: zuerst Zentren mit kleiner Summe |E_pq|
        while True:
            # weitere Zentren, falls durch Kreuzterme noetig
            for (p,q),a in list(Z.items()):
                if a and p==q and p not in fertig and (b,p) in nichtfrei: offen.add(p)
                if a and p!=q and p not in fertig and q not in fertig and not ({p,q}&offen): offen.add(p if (b,p) in nichtfrei else q)
            if not offen: break
            p=min(offen,key=lambda p:(sum(abs(Z.get((min(p,q),max(p,q)),0)) for q in nachbarn[b][p] if q not in fertig),p)); offen.discard(p); fertig.add(p); De=Z.pop((p,p),0); L=[(q,Z.pop((min(p,q),max(p,q)),0)) for q in sorted(nachbarn[b][p]) if q not in fertig]; L=[(q,a) for q,a in L if a]
            if De==0 and not L: continue
            assert De>0,(b,p,De); minD=De if minD is None else min(minD,De); s=vierquadrate(De,rng,bool(L)); anz[len(s)]+=1; sa=np.array(s,np.int64); T={}
            if L:
                lim,tab=tabelle(s)
                for q,a in L: t=np.rint(a*sa/De).astype(np.int64); dl=a-int(t@sa); assert abs(dl)<=lim; t=t+tab[dl+lim]; assert int(t@sa)==a; T[q]=t
            for i in range(len(s)): zeilen[b].append({p:int(sa[i]),**{q:int(t[i]) for q,t in T.items() if t[i]}})
            qs=sorted(T); 
            for i1,q1 in enumerate(qs):
                for q2 in qs[i1:]:
                    if q1==q2:
                        if (b,q1) in nichtfrei: Z[(q1,q1)]-=int(T[q1]@T[q1])
                    elif q2 in nachbarn[b][q1]: Z[(q1,q2)]-=int(T[q1]@T[q2])
        assert not any(Z.values()),(b,[k for k,a in Z.items() if a][:5])
    nz=[len(z) for z in zeilen]; print('Korrekturzeilen',sum(nz),'je Typ',{t:(sum(n for n,x_ in zip(nz,D.bl) if x_['t'][:2]==t),max(n for n,x_ in zip(nz,D.bl) if x_['t'][:2]==t)) for t in ((3,2),(1,4),(1,2))},'kleinstes E_pp',minD,'Zahl der Quadrate',dict(anz),f'{time.time()-t0:.0f}s',flush=True)
    # Zeilen in Flaggenkoordinaten, Gram-Matrizen, Pruefung aller Ungleichungen in ganzen Zahlen
    haupt=[(GB[b]@v[b]).T for b in range(D.nb)]; korr=[]
    for b in range(D.nb):
        W=np.zeros((len(zeilen[b]),GB[b].shape[1]),np.int64)
        for i,z in enumerate(zeilen[b]):
            for p,a in z.items(): W[i,p]=a
        korr.append(W@GB[b].T)
    pickle.dump(dict(A=A,KS=d['KS'],haupt=haupt,korr=korr),open(sys.argv[3],'wb')); print('groesste Eintraege',max(np.abs(h).max() for h in haupt),max(np.abs(k).max() for k in korr if k.size))
    sc=np.array([b['sc'] for b in D.bl]); G=np.empty(D.nq,np.int64)
    for b in range(D.nb): Y=haupt[b].T@haupt[b]+korr[b].T@korr[b]; a,e=D.off[b],D.off[b+1]; G[a:e]=Y[D.I[a:e],D.J[a:e]]
    cnt=np.rint(D.v.astype(np.float64)/sc[D.blk[D.ix]]*np.where(D.I[D.ix]==D.J[D.ix],1.0,np.sqrt(2))).astype(np.int64); s_=cnt*G[D.ix]; cs=np.concatenate([[0],np.cumsum(s_)]) if False else None
    tot=np.add.reduceat(s_,D.ip[:-1]); c18=np.rint(D.c*18).astype(np.int64); wert=4*A*(c18-2)-4*d['KS']*np.load('g324.npy')-tot; T1=np.load('T1.npy'); ist=np.zeros(D.N,bool); ist[T1]=True
    print('Gleichungen genau erfuellt:',bool((wert[T1]==0).all()),'| kleinster Wert der uebrigen',int(wert[~ist].min()),'negativ',int((wert[~ist]<0).sum()),'(Einheit 72 A =',72*A,', relativ',wert[~ist].min()/(72*A),')',f'{time.time()-t0:.0f}s')
