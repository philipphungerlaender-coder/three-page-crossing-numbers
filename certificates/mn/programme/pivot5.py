"""Ganzzahlige Elimination der Funktionale (rohe Spalten F_pq), Pivots +-1 nach Kuerzen jeder offenen Zeile durch den gemeinsamen Teiler. Speichert die Zeilenoperationen fuer die rechte Seite."""
import pickle,sys,time,numpy as np,collections
s=pickle.load(open('schaelen.pkl','rb')); S=s['S']; g=s['g']; nT=len(g); t0=time.time(); seed=int(sys.argv[1]); rng=np.random.default_rng(seed); aus=sys.argv[3]
stufe=np.array([x[0] for x in S]); strafe=np.array(eval(sys.argv[2]))[stufe]
M=np.zeros((nT,len(S)),np.int32)
for j,x in enumerate(S): M[x[4],j]=x[5]
zeilen=np.arange(nT); piv=[]; ops=[]; mx=1; teiler=collections.Counter()
while len(M):
    A=np.abs(M); r_,c_=np.where(A==1)
    if not len(r_): print('keine Pivots +-1 mehr, offen',len(M)); break
    nr=(M!=0).sum(1); cs=A.sum(0,dtype=np.int64)
    w=(nr[r_]-1)*float(sys.argv[4])+(cs[c_]-1)*1.0+strafe[c_]+0.2*rng.random(len(r_)); o=np.argsort(w,kind='stable')[:3000]; br=[];bc=[]
    for x in o:
        r,c=int(r_[x]),int(c_[x])
        if w[x]>w[o[0]]*1.3+2.0 or len(br)>=30: break
        if r in br or c in bc: continue
        if br and (np.any(M[br,c]) or np.any(M[r,bc])): continue
        br.append(r); bc.append(c)
    weg=np.zeros(len(M),bool); ge=np.zeros(len(M),bool)
    for r,c in zip(br,bc):
        v=int(M[r,c]); zz=np.nonzero(M[:,c])[0]; zz=zz[zz!=r]; zz=zz[~weg[zz]]; sp=np.nonzero(M[r])[0]; f=M[zz,c]*v
        if len(zz): M[np.ix_(zz,sp)]-=f[:,None]*M[r,sp][None,:]; ge[zz]=True
        ops.append(('p',int(zeilen[r]),int(c),v,[int(z) for z in zeilen[zz]],[int(x) for x in f],sp.astype(np.int32),M[r,sp].astype(np.int32).copy())); piv.append((int(zeilen[r]),int(c),v)); weg[r]=True
    ge&=~weg; ix=np.where(ge)[0]
    if len(ix):
        gg=np.gcd.reduce(np.abs(M[ix]),axis=1)
        for i,q in zip(ix,gg):
            if q>1: M[i]//=q; ops.append(('t',int(zeilen[i]),int(q))); teiler[int(q)]+=1
    M=M[~weg]; zeilen=zeilen[~weg]; nn=M.any(1)
    if (~nn).any(): M=M[nn]; zeilen=zeilen[nn]
    m=int(np.abs(M).max()) if len(M) else 0; mx=max(mx,m)
    if len(piv)%100<len(br): print(f'{time.time()-t0:.0f}s Pivots {len(piv)} offen {len(M)} groesster Eintrag jetzt {m}, bisher {mx} Dichte {(M!=0).mean() if len(M) else 0:.4f} je Stufe {dict(collections.Counter(int(stufe[j]) for _,j,_ in piv))}',flush=True)
    if m>float(sys.argv[5]): print('Ende der ersten Phase'); break
print('Pivots',len(piv),'offen',len(M),'groesster Eintrag',mx,'je Stufe',dict(collections.Counter(int(stufe[j]) for _,j,_ in piv)),'Teiler',dict(teiler),f'{time.time()-t0:.0f}s')
pickle.dump(dict(piv=piv,ops=ops,offen=zeilen,M=M,ok=len(M)==0),open(aus,'wb'))
