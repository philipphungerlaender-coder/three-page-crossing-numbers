"""Erzwungene Gleichungen am Wert 1/9: KPS-Zeichnung mit hoechstens einer Randecke. Eine Ecke am Ende ihrer Gruppe darf zu allen Ecken der benachbarten Gruppe beliebige Seiten haben (gleiche Kosten in erster Ordnung).
T0: Konfigurationen mit erzwungenem Abstand 0; U: je Typ die Flaggenvektoren, auf denen Q verschwinden muss."""
import sys,itertools,pickle,collections,numpy as np
from objekt import Konf,seite,raum
K=3
def konfigurationen(KF,p=3,r=4,rand=True):
    out=set()
    for ga in itertools.combinations_with_replacement((0,2,4),p):
        for gb in itertools.combinations_with_replacement((1,3,5),r):
            seq=sorted([(g,0,i) for i,g in enumerate(ga)]+[(g,1,i) for i,g in enumerate(gb)]); n=len(seq); S=[(t,i) for g,t,i in seq]
            def eintrag(frei):
                out.add(int(KF.index(S,lambda a,b: frei.get((a,b),seite(ga[a],gb[b])))))
            eintrag({})
            if not rand: continue
            for k in range(n):
                g,t,i=seq[k]
                for ri in (1,-1):
                    nb=seq[(k+ri)%n]
                    if nb[0]==g and not (n>1 and all(x[0]==g for x in seq)): 
                        if not ((k+ri)%n!=k+ri and False): continue      # nicht am Ende der Gruppe
                    h=(g+ri)%6; W=[(x[1],x[2]) for x in seq if x[0]==h]
                    if not W: continue
                    for far in itertools.product(range(3),repeat=len(W)):
                        fr={}
                        for (t2,j),c in zip(W,far): fr[(i,j) if t==0 else (j,i)]=c
                        eintrag(fr)
    return np.array(sorted(out))
def kernvektoren2(typ,flaggen,t,rand=True):
    wort,tc=typ; n=len(wort); p0,r0,p1,r1=t; ia=[i for i,x in enumerate(wort) if x==0]; ib=[i for i,x in enumerate(wort) if x==1]
    dig=[(tc//K**(p0*r0-1-i))%K for i in range(p0*r0)]; D={(ia[a],ib[b]):dig[a*r0+b] for a in range(p0) for b in range(r0)}; idx={f:i for i,f in enumerate(flaggen)}; out=set()
    def rek(l,us):
        if l==n: yield tuple(us); return
        rng=range(0,6) if l==0 else range(us[-1],us[0]+7)
        for u in rng:
            if (u%2)==wort[l]: yield from rek(l+1,us+[u])
    for mir in (0,1):
        def sei(ua,ub): ga,gb=(ua%6,ub%6) if not mir else ((-ua)%6,(-ub)%6); return seite(ga,gb)
        for us in rek(0,[]):
            ue=list(us)+[us[0]+6]
            for spez in [None]+([(l,ri) for l in range(n) for ri in (1,-1)] if rand else []):
                if spez:
                    l,ri=spez
                    # am Ende der Gruppe: naechste Wurzel in dieser Richtung nicht in derselben Gruppe
                    if ri==1 and ue[l+1]==ue[l]: continue
                    if ri==-1 and (ue[l-1]==ue[l] if l>0 else ue[n-1]==ue[0]+6): continue
                    nach=(us[l]+ri)%6
                mp={}; ok=True
                for a in ia:
                    for b in ib:
                        if spez and ((l==a and us[b]%6==nach) or (l==b and us[a]%6==nach)): continue
                        x=sei(us[a],us[b])
                        if mp.setdefault(x,D[(a,b)])!=D[(a,b)]: ok=False
                if not ok or len(set(mp.values()))!=len(mp): continue
                frei=[x for x in range(3) if x not in mp]; ziel=[x for x in range(3) if x not in mp.values()]
                for per in itertools.permutations(ziel):
                    pi=dict(mp); pi.update(zip(frei,per))
                    def lagen(typb):
                        """je Gruppe die moeglichen (Luecke, u, Farben zu den Wurzeln der anderen Art)"""
                        L=collections.defaultdict(list); W=ia if typb==1 else ib
                        for k in range(n):
                            for u in range(ue[k],ue[k+1]+1):
                                if u%2!=typb: continue
                                if spez and wort[l]==typb and u%6==us[l]%6:
                                    if ri==1 and k==l and u==ue[k]: continue            # hinter der letzten Ecke der Gruppe liegt nichts
                                    if ri==-1 and (k==l-1 or (l==0 and k==n-1)) and u==ue[k+1]: continue
                                fa=[]
                                for w in W:
                                    if spez and w==l and u%6==nach: fa.append((0,1,2))
                                    else: fa.append((pi[sei(us[w],u) if typb==1 else sei(u,us[w])],))
                                for f in itertools.product(*fa): L[u%6].append((k+1,u,f))
                        return [L[g] for g in sorted(L)]
                    La=lagen(0) if p1 else None; Lb=lagen(1) if r1 else None
                    if p1==0 or r1==0:
                        Lx=Lb if r1 else La; tb=1 if r1 else 0
                        for wahl in itertools.product(*Lx):
                            v=[]
                            for g,u,f in wahl:
                                c=0
                                for x in f: c=c*K+x
                                v.append(idx[(((g,tb),),c)])
                            out.add(tuple(sorted(v)))
                    else:
                        for wa in itertools.product(*La):
                            for wb in itertools.product(*Lb):
                                v=[]
                                for ga,ua,fa in wa:
                                    for gb,ub,fb in wb:
                                        alle=sorted([(ga,ua,0,fa),(gb,ub,1,fb)],key=lambda x:(x[0],x[1])); lg=tuple((x[0],x[2]) for x in alle); c=0
                                        for x in alle:
                                            for y in x[3]: c=c*K+y
                                        c=c*K+pi[sei(ua,ub)]; v.append(idx[(lg,c)])
                                out.add(tuple(sorted(v)))
    return sorted(out)
if __name__=="__main__":
    import time
    B=pickle.load(open('b34.pkl','rb')); KF=Konf(B); T1=konfigurationen(KF,rand=False); T0=konfigurationen(KF); tr=pickle.load(open('kps34.pkl','rb'))['tr']; print('ohne Rand',len(T1),(T1==np.array(sorted(tr))).all(),'mit Rand',len(T0)); np.save('T0.npy',T0)
    U=[]; alt=pickle.load(open('U0.pkl','rb')); t0=time.time()
    for b,u0 in zip(B['bl'],alt):
        kv=kernvektoren2(b['typ'],b['flaggen'],b['t'],rand=False); a,_=raum(kv,b['n']); assert a.shape[1]==u0.shape[1],(b['typ'],a.shape,u0.shape)
        kv=kernvektoren2(b['typ'],b['flaggen'],b['t']); u,_=raum(kv,b['n']) if len(kv)<20000 else (None,None)
        if u is None:
            V=np.zeros((b['n'],b['n']))
            for v in kv: w=np.zeros(b['n']); np.add.at(w,list(v),1.0); V+=np.outer(w,w)
            e,W=np.linalg.eigh(V); r=(e>1e-9*e[-1]).sum(); u=W[:,-r:]
        U.append(u); 
    pickle.dump(U,open('U2.pkl','wb')); c=collections.Counter((b['t'][:2],b['n'],a.shape[1],u.shape[1]) for b,a,u in zip(B['bl'],alt,U)); print(f'{time.time()-t0:.0f}s'); [print(k,v) for k,v in sorted(c.items())]
