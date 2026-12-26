"""Rest nach pivot5: Gitter der verbliebenen Spalten, LLL mit Transformation. Ausgabe: phase2.pkl"""
import pickle,sys,time,numpy as np,flint
d=pickle.load(open(sys.argv[1],'rb')); M=d['M'].astype(np.int64); r=1259-len(d['piv']); s=pickle.load(open('schaelen.pkl','rb')); st=np.array([x[0] for x in s['S']]); t0=time.time(); print('Rest',M.shape,'Rang soll',r)
P=2**31-1
# unabhaengige Zeilen mit kleinen Eintraegen
o=np.argsort((M.astype(float)**2).sum(1)); nz=np.where(M.any(0))[0]; print('Spalten ungleich 0',len(nz))
rng=np.random.default_rng(0); X=rng.integers(0,2**15,(len(nz),r+30)); A=np.asarray(M[:,nz]@X)%P
sel=[]; W=np.zeros((0,A.shape[1]),dtype=object); B=A[o].astype(object).copy(); 
piv=[]; R=[]
for i in range(len(o)):
    v=B[i].copy()
    for (c,w) in R:
        if v[c]: v=(v-v[c]*w)%P
    n=np.nonzero(v)[0]
    if len(n): c=int(n[0]); v=(v*pow(int(v[c]),-1,P))%P; R.append((c,v)); sel.append(int(o[i]))
    if len(sel)==r: break
print('unabhaengige Zeilen',len(sel),f'{time.time()-t0:.0f}s'); Z=M[np.ix_(sel,nz)]
# verschiedene Spalten
key={}; norm=np.abs(Z).sum(0)+np.array([0,0,3])[st[nz]]
for j in np.argsort(norm,kind='stable'):
    v=Z[:,j]
    if not v.any(): continue
    k=v.tobytes() if v[np.nonzero(v)[0][0]]>0 else (-v).tobytes()
    key.setdefault(k,j)
js=np.array(list(key.values())); print('verschiedene Spalten',len(js),'Betragssummen',np.quantile(norm[js],[0,.1,.5,.9,1]))
def index(js):
    H=flint.fmpz_mat(len(js),r,[int(x) for x in Z[:,js].T.ravel()]).hnf(); dd=1
    for i in range(r): dd*=int(H[i,i])
    return dd
k=int(sys.argv[2])
# gierig: Spalten, die den Rang erhoehen (modulo P), kleine zuerst
ZP=Z[:,js]%P; E=[]; basis=[]; Rr=ZP.astype(object).copy(); 
Y=ZP.astype(np.int64).copy(); benutzt=np.zeros(len(js),bool); offenz=np.ones(r,bool)
for t_ in range(r):
    c=np.where(Y.any(0)&~benutzt)[0]
    if not len(c): break
    c=c[0]; benutzt[c]=True; basis.append(c); zi=int(np.nonzero(Y[:,c])[0][0]); inv=pow(int(Y[zi,c]),-1,P); zr=(Y[zi].astype(object)*inv)%P; f=Y[:,c].copy(); f[zi]=0; nzr=np.nonzero(f)[0]
    for i in nzr: Y[i]=np.asarray((Y[i].astype(object)-int(f[i])*zr)%P,dtype=np.int64)
    Y[zi]=0
print('gierige Basis',len(basis),'Betragssummen max',norm[js[basis]].max(),f'{time.time()-t0:.0f}s',flush=True)
def index(jj):
    H=flint.fmpz_mat(len(jj),r,[int(x) for x in Z[:,jj].T.ravel()]).hnf(); dd=1
    for i in range(r): dd*=int(H[i,i])
    return dd
jz=js; drin=set(basis); rest=[]
for runde in range(k):
    for i in range(r):
        for c in np.nonzero(Z[i,jz])[0]:
            if int(c) not in drin: drin.add(int(c)); rest.append(int(c)); break
    jj=jz[basis+rest]; dd=index(jj); print('Runde',runde,'Index mit',len(jj),'Spalten',dd if dd<10**30 else f'~10^{len(str(dd))}',f'{time.time()-t0:.0f}s',flush=True)
    if dd==1: break
# fehlende Spalten aufnehmen, bis das Gitter vollstaendig ist
def hnf(jj): 
    H=flint.fmpz_mat(len(jj),r,[int(x) for x in Z[:,jj].T.ravel()]).hnf(); return flint.fmpz_mat(r,r,[H[i,j] for i in range(r) for j in range(r)])
def det(H):
    dd=1
    for i in range(r): dd*=int(H[i,i])
    return dd
H=hnf(jz[basis+rest]); voll=det(hnf(jz)); print('voller Index',f'{time.time()-t0:.0f}s',flush=True); kand=[i for i in range(len(jz)) if i not in drin]
while det(H)!=voll:
    # v = y H loesen (H obere Dreiecksform): Test aller Kandidaten modulo Ganzzahligkeit ueber den Nenner
    Nm,den=H.inv().numer_denom(); den=int(den); NN=np.array([[int(Nm[i,j])%den for j in range(r)] for i in range(r)],dtype=object); V=Z[:,jz[kand]].T.astype(object); Q=(V@NN)%den; schlecht=np.where((Q!=0).any(1))[0]
    print('Verhaeltnis',det(H)//voll,'Kandidaten ausserhalb',len(schlecht),f'{time.time()-t0:.0f}s',flush=True)
    if not len(schlecht): print('Abbruch'); break
    neu=[kand[i] for i in schlecht[:20]]; rest+=neu; drin|=set(neu); kand=[i for i in kand if i not in drin]; H=hnf(jz[basis+rest])
js=jz[basis+rest]; print('Spalten',len(js))
n=len(js); Wg=int(sys.argv[4]) if len(sys.argv)>4 else 4096; A=flint.fmpz_mat(n,r+n)
for i in range(n):
    for j in range(r): A[i,j]=Wg*int(Z[j,js[i]])
    A[i,r+i]=1
L=A.lll(); print('LLL fertig',n,f'{time.time()-t0:.0f}s',flush=True); Y=np.array([[int(L[i,j]) for j in range(r+n)] for i in range(n)],dtype=object); null=[i for i in range(n) if not Y[i,:r].any()]; nn=[i for i in range(n) if Y[i,:r].any()]
print('Kern',len(null),'groesster Eintrag',max(abs(Y[null][:,r:]).max(1)) if null else 0,'Basis',len(nn),'Eintraege Bild',abs(Y[nn][:,:r]).max()//Wg,'Transformation',abs(Y[nn][:,r:]).max())
assert ((Z[:,js].astype(object)@Y[nn][:,r:].T).T*Wg==Y[nn][:,:r]).all()
pickle.dump(dict(quelle=sys.argv[1],sel=[int(d['offen'][i]) for i in sel],selpos=[int(i) for i in sel],spalten=[int(nz[j]) for j in js],L=[[int(x)//Wg for x in Y[i,:r]] for i in nn],U=[[int(x) for x in Y[i,r:]] for i in nn],K=[[int(x) for x in Y[i,r:]] for i in null]),open(sys.argv[3],'wb'))
