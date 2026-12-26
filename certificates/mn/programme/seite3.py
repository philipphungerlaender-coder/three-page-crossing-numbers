"""Erzwungene Gleichungen am Wert 1/9, zweite Stufe. Eine Ecke l am Ende ihrer Gruppe (Seite ri) darf zu allen Ecken der Nachbargruppe g+ri beliebige Seiten haben (wie seite2.py);
dazu hoechstens eine weitere geaenderte Kante (l,v), v die aeusserste Ecke (Seite ri) der gegenueberliegenden Gruppe g+3 (dann Seite wie (g,g-ri)) oder der anderen Nachbargruppe g-ri (beliebige Seite)."""
import sys,itertools,pickle,collections,numpy as np
from objekt import Konf,seite,raum
K=3
def konfigurationen3(KF,p=3,r=4,extra=True):
    out=set()
    for ga in itertools.combinations_with_replacement((0,2,4),p):
        for gb in itertools.combinations_with_replacement((1,3,5),r):
            seq=sorted([(g,0,i) for i,g in enumerate(ga)]+[(g,1,i) for i,g in enumerate(gb)]); n=len(seq); S=[(t,i) for g,t,i in seq]
            sg=lambda g,h: seite(g%6,h%6) if g%2==0 else seite(h%6,g%6)
            def eintrag(frei): out.add(int(KF.index(S,lambda a,b: frei.get((a,b),seite(ga[a],gb[b])))))
            def aussen(h,ri):
                """aeusserste Ecke der Gruppe h auf der Seite ri"""
                W=[k for k in range(n) if seq[k][0]==h]
                return None if not W else (W[-1] if ri==1 else W[0])
            eintrag({})
            for k in range(n):
                g,t,i=seq[k]
                for ri in (1,-1):
                    if aussen(g,ri)!=k: continue
                    kante=lambda j,t=t,i=i: (i,seq[j][2]) if t==0 else (seq[j][2],i)
                    W=[j for j in range(n) if seq[j][0]==(g+ri)%6]; EX=[{}]
                    if extra:
                        v=aussen((g+3)%6,ri)
                        if v is not None: EX.append({kante(v):sg(g,g-ri)})
                        v=aussen((g-ri)%6,ri)
                        if v is not None: EX+=[{kante(v):c} for c in range(3)]
                    for far in itertools.product(range(3),repeat=len(W)):
                        fr={kante(j):c for j,c in zip(W,far)}
                        for e in EX: eintrag({**fr,**e})
    return np.array(sorted(out))
def kernvektoren3(typ,flaggen,t,extra=True):
    wort,tc=typ; n=len(wort); p0,r0,p1,r1=t; ia=[i for i,x in enumerate(wort) if x==0]; ib=[i for i,x in enumerate(wort) if x==1]
    dig=[(tc//K**(p0*r0-1-i))%K for i in range(p0*r0)]; D={(ia[a],ib[b]):dig[a*r0+b] for a in range(p0) for b in range(r0)}; idx={f:i for i,f in enumerate(flaggen)}; out=set()
    def rek(l,us):
        if l==n: yield tuple(us); return
        rng=range(0,6) if l==0 else range(us[-1],us[0]+7)
        for u in rng:
            if (u%2)==wort[l]: yield from rek(l+1,us+[u])
    for mir in (0,1):
        def sei(ua,ub): ga,gb=(ua%6,ub%6) if not mir else ((-ua)%6,(-ub)%6); return seite(ga,gb)
        def se2(u,w): return sei(u,w) if u%2==0 else sei(w,u)
        for us in rek(0,[]):
            ue=list(us)+[us[0]+6]
            def ist_aussen(s,ri): return ue[s+1]!=ue[s] if ri==1 else (ue[s-1]!=ue[s] if s>0 else ue[n-1]!=ue[0]+6)
            faelle=[(None,0,None,None)]
            for l in range(n):
                for ri in (1,-1):
                    if not ist_aussen(l,ri): continue
                    faelle.append((l,ri,None,None))
                    if extra:
                        for v in range(n):
                            if wort[v]==wort[l] or not ist_aussen(v,ri): continue
                            if (us[v]-us[l])%6==3: faelle.append((l,ri,v,'gegen'))
                            if (us[v]-us[l]+ri)%6==0: faelle.append((l,ri,v,'fern'))
            for l,ri,vv,art in faelle:
                nach=(us[l]+ri)%6 if l is not None else None; sond=[s for s in (l,vv) if s is not None]
                mp={}; ok=True
                for a in ia:
                    for b in ib:
                        if l is not None and ((l==a and us[b]%6==nach) or (l==b and us[a]%6==nach)): continue
                        x=sei(us[a],us[b])
                        if vv is not None and {a,b}=={l,vv}:
                            if art=='fern': continue
                            x=se2(us[l],us[l]-ri)
                        if mp.setdefault(x,D[(a,b)])!=D[(a,b)]: ok=False
                if not ok or len(set(mp.values()))!=len(mp): continue
                frei=[x for x in range(3) if x not in mp]; ziel=[x for x in range(3) if x not in mp.values()]
                for per in itertools.permutations(ziel):
                    pi=dict(mp); pi.update(zip(frei,per))
                    def lagen(typb):
                        L=collections.defaultdict(list); W=ia if typb==1 else ib
                        for k in range(n):
                            for u in range(ue[k],ue[k+1]+1):
                                if u%2!=typb: continue
                                weg=False
                                for s in sond:
                                    if wort[s]==typb and u%6==us[s]%6:
                                        if ri==1 and k==s and u==ue[k]: weg=True
                                        if ri==-1 and (k==s-1 or (s==0 and k==n-1)) and u==ue[k+1]: weg=True
                                if weg: continue
                                fa=[]
                                for w in W:
                                    if l is not None and w==l and u%6==nach: fa.append((0,1,2))
                                    else: fa.append((pi[sei(us[w],u) if typb==1 else sei(u,us[w])],))
                                for f in itertools.product(*fa): L[u%6].append((k+1,u,f))
                        return [L[g] for g in sorted(L)]
                    La=lagen(0) if p1 else None; Lb=lagen(1) if r1 else None
                    if p1==0 or r1==0:
                        Lx=Lb if r1 else La; tb=1 if r1 else 0
                        # statt aller Produkte: Raum = Summe; ein Grundvektor und je Gruppe die Unterschiede
                        out.add(('E',tuple(tuple(sorted(set(idx[(((g,tb),),sum(x*K**(len(f)-1-i) for i,x in enumerate(f)))] for g,u,f in LL))) for LL in Lx)))
                    else:
                        # Produkte der Lagen von a und b: Matrixform, Raum aufgespannt von allen Produkten
                        A=[]; 
                        for LA in La:
                            zz=[]
                            for ga,ua,fa in LA:
                                zeile=[]
                                for LB in Lb:
                                    q=[]
                                    for gb,ub,fb in LB:
                                        alle=sorted([(ga,ua,0,fa),(gb,ub,1,fb)],key=lambda x:(x[0],x[1])); lg=tuple((x[0],x[2]) for x in alle); c=0
                                        for x in alle:
                                            for y in x[3]: c=c*K+y
                                        c=c*K+pi[sei(ua,ub)]; q.append(idx[(lg,c)])
                                    zeile.append(tuple(q))
                                zz.append(tuple(zeile))
                            A.append(tuple(zz))
                        out.add(('P',tuple(A)))
    return out
def raum3(kv,n,tol=1e-9):
    """Aufspann: 'E': ein Element je Gruppe, Summe der Indikatoren; 'P': je a-Gruppe und je b-Gruppe eine Wahl"""
    V=np.zeros((n,n)); 
    def dazu(M):
        nonlocal V
        V+=M@M.T
    for art,x in kv:
        if art=='E':
            v=np.zeros(n)
            for L in x: v[L[0]]+=1
            S=[v]
            for L in x:
                for j in L[1:]: w=np.zeros(n); w[L[0]]-=1; w[j]+=1; S.append(w)
            dazu(np.array(S).T)
        else:
            # Wahl i_g je a-Gruppe g, j_h je b-Gruppe h: Summe_{g,h} e[A[g][i_g][h][j_h]]; aufgespannt von Grundwahl, Aenderung einer Wahl, Aenderung je einer Wahl von a und b
            gA=len(x); gB=len(x[0][0]); g0=[0]*gA; S=[]
            def vek(ia_,ib_):
                v=np.zeros(n)
                for g in range(gA):
                    for h in range(gB): v[x[g][ia_[g]][h][ib_[h]]]+=1
                return v
            b0=[0]*gB; grund=vek(g0,b0); S.append(grund)
            for g in range(gA):
                for i in range(len(x[g])):
                    ia_=list(g0); ia_[g]=i
                    if i: S.append(vek(ia_,b0)-grund)
                    for h in range(gB):
                        for j in range(1,len(x[g][0][h])):
                            ib_=list(b0); ib_[h]=j
                            if i==0 and g>0: continue
                            S.append(vek(ia_,ib_)-vek(ia_,b0)-(vek(g0,ib_)-grund if i else 0))
            dazu(np.array(S).T)
    e,W=np.linalg.eigh(V); r=int((e>tol*max(e[-1],1e-300)).sum()); return W[:,n-r:],e
if __name__=="__main__":
    import time
    B=pickle.load(open('b34.pkl','rb')); KF=Konf(B); T0=np.load('T0.npy'); Ta=konfigurationen3(KF,extra=False); print('ohne Zusatz',len(Ta),(Ta==T0).all() if len(Ta)==len(T0) else 'anders'); T1=konfigurationen3(KF); print('mit Zusatz',len(T1),'enthaelt T0',np.isin(T0,T1).all()); np.save('T1.npy',T1)
    U2=pickle.load(open('U2.pkl','rb')); U=[]; t0=time.time(); c=collections.Counter()
    for b,u2 in zip(B['bl'],U2):
        a,ea=raum3(kernvektoren3(b['typ'],b['flaggen'],b['t'],extra=False),b['n']); u,e=raum3(kernvektoren3(b['typ'],b['flaggen'],b['t']),b['n']); U.append(u); lu=min(len(e)-u.shape[1],len(e)-1); c[(b['t'][:2],b['n'],u2.shape[1],a.shape[1],u.shape[1])]+=1
        print(b['t'],b['n'],'alt',u2.shape[1],'neu ohne Zusatz',a.shape[1],'mit',u.shape[1],'Luecke',f'{e[lu]/e[-1]:.1e} {e[max(lu-1,0)]/e[-1]:.1e}',f'{time.time()-t0:.0f}s',flush=True) if c[(b['t'][:2],b['n'],u2.shape[1],a.shape[1],u.shape[1])]==1 else None
    pickle.dump(U,open('U3.pkl','wb')); [print(k,v) for k,v in sorted(c.items())]
