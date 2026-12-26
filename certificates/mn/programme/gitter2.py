"""LLL-reduzierte ganzzahlige Basis des Gitters U_b^senkrecht. Eingabe erzeuger.pkl, Ausgabe gitter.pkl: je Block Matrix B (n x k, ganzzahlig, Spalten = Basis)"""
import pickle,time,numpy as np,flint,sys
E=pickle.load(open('erzeuger.pkl','rb')); out=[]; t0=time.time(); st=[]
for nr,e in enumerate(E):
    n=e['n']; ber=e['ber']; k=len(ber); idx={i:j for j,i in enumerate(ber)}; frei=[i for i in range(n) if i not in idx]; B=np.zeros((n,n-e['rang']),np.int64)
    for j,i in enumerate(frei): B[i,j]=1
    if k and e['rang']<k:
        M=flint.fmpz_mat(len(e['S']),k)
        for r,t in enumerate(e['S']):
            for i,x in t: M[r,idx[i]]=x
        # gesaettigtes Gitter des Kerns: N aus der hermiteschen Form von (M^T | I)
        r=e['rang']; A=flint.fmpz_mat(k,len(e['S'])+k)
        for i in range(k):
            for j in range(len(e['S'])): A[i,j]=M[j,i]
            A[i,len(e['S'])+i]=1
        H=A.hnf(); N=flint.fmpz_mat(k-r,k)
        for i in range(k-r):
            for j in range(k): N[i,j]=H[r+i,len(e['S'])+j]
            assert all(H[r+i,j]==0 for j in range(len(e['S'])))
        L=N.lll(); 
        for a in range(k-r):
            for j in range(k): B[ber[j],len(frei)+a]=int(L[a,j])
    chk=0
    for t in e['S']:
        v=np.zeros(n,np.int64)
        for i,x in t: v[i]=x
        chk=max(chk,np.abs(v@B).max() if B.shape[1] else 0)
    assert chk==0; out.append(B); T=B[:,len(frei):]; st.append((n,B.shape[1],T.shape[1],int(np.abs(T).max()) if T.size else 0,int((T!=0).sum(0).max()) if T.size else 0))
    if n>200 or nr%25==0: print(nr,'n',n,'Dim',B.shape[1],'davon nicht Einheitsvektoren',T.shape[1],'groesster Eintrag',st[-1][3],'groesste Stuetze',st[-1][4],f'{time.time()-t0:.0f}s',flush=True)
pickle.dump(out,open('gitter.pkl','wb'))
