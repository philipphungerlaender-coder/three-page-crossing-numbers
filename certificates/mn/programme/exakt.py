"""Ganzzahlige Loesung x der Gleichungen Summe_j x_j C_j = r (C_j = Funktional der Spalte j, rohe Spalten F_pq). Klasse Exakt mit loese(r)."""
import pickle,sys,time,numpy as np,flint
class Exakt:
    def __init__(s,pc='pc.pkl',ph='phase2.pkl'):
        q=pickle.load(open('schaelen.pkl','rb')); s.S=q['S']; s.g=q['g']; s.nT=len(s.g); s.d=pickle.load(open(pc,'rb')); s.e=pickle.load(open(ph,'rb')); s.L=flint.fmpz_mat([[int(x) for x in z] for z in s.e['L']]); s.U=np.array(s.e['U'],dtype=np.int64); s.K=np.array(s.e['K'],dtype=np.int64); s.KG=np.linalg.pinv(s.K.astype(float)); s.J=sorted(set([j for _,j,_ in s.d['piv']])|set(s.e['spalten'])); s.LT=s.L.transpose()
    def bild(s,x):
        """x: dict Spalte -> Wert ; Ergebnis Vektor (Python-Zahlen)"""
        r=[0]*s.nT
        for j,v in x.items():
            if v:
                for a,d in zip(s.S[j][4],s.S[j][5]): r[a]+=d*v
        return r
    def genau(s,r):
        """r: normierte rechte Seite (schon durch g geteilt), Python-Zahlen"""
        R=[int(a) for a in r]
        for o in s.d['ops']:
            if o[0]=='p':
                k=R[o[1]]
                if k:
                    for z,f in zip(o[4],o[5]): R[z]-=f*k
            else: assert R[o[1]]%o[2]==0,'nicht teilbar'; R[o[1]]//=o[2]
        rs=flint.fmpz_mat(len(s.e['sel']),1,[R[a] for a in s.e['sel']]); y=s.LT.solve(rs) ; yy=[y[i,0] for i in range(len(s.e['sel']))]; assert all(int(a.q)==1 for a in yy),'nicht im Gitter'; yy=np.array([int(a.p) for a in yy],dtype=object); xe=yy@s.U.astype(object)
        for _ in range(3): c=np.rint(xe.astype(float)@s.KG).astype(np.int64); xe=xe-c.astype(object)@s.K.astype(object)
        x={j:int(v) for j,v in zip(s.e['spalten'],xe) if v}
        X=np.zeros(len(s.S),dtype=object)
        for j,v in x.items(): X[j]=v
        for o in reversed(s.d['ops']):
            if o[0]=='p':
                sp,va=o[6],o[7]; t=R[o[1]]; w=X[sp]; nz=np.nonzero(w)[0]
                for i in nz: 
                    if sp[i]!=o[2]: t-=int(va[i])*int(w[i])
                X[o[2]]=t*o[3]
        return {int(j):int(X[j]) for j in np.nonzero(X)[0]}
    def loese(s,r,runden=4,laut=True):
        import scipy.sparse as sp
        J=s.J; R=[];C=[];V=[]
        for i,j in enumerate(J): R+=s.S[j][4]; C+=[i]*len(s.S[j][4]); V+=s.S[j][5]
        M=sp.csr_matrix((np.array(V,float),(R,C)),shape=(s.nT,len(J))); Md=M.toarray(); G=Md@Md.T; ew,W=np.linalg.eigh(G); k=ew>1e-9*ew[-1]; x0=Md.T@(W[:,k]@((W[:,k].T@np.array([float(a) for a in r]))/ew[k]))
        if laut: print('Rang',k.sum(),'kleinster Eigenwert',ew[k][0],'reelle Loesung max',np.abs(x0).max(),'rms',np.sqrt((x0**2).mean()))
        x={j:int(v) for j,v in zip(J,np.rint(x0)) if v}; b=s.bild(x); r1=[int(a)-c for a,c in zip(r,b)]; 
        if laut: print('Rest nach Runden max',max(abs(a) for a in r1))
        x1=s.genau(r1); 
        if laut: print('Korrektur max',max(abs(a) for a in x1.values()),'Zahl',len(x1))
        for j,v in x1.items(): x[j]=x.get(j,0)+v
        x={j:v for j,v in x.items() if v}; b=s.bild(x); assert all(int(a)==c for a,c in zip(r,b)); return x
if __name__=="__main__":
    E=Exakt(); d=pickle.load(open(sys.argv[1],'rb')); r=[int(a) for a in d['rest']]; assert all(a%int(g)==0 for a,g in zip(r,E.g)); r=[a//int(g) for a,g in zip(r,E.g)]; t=time.time(); x=E.loese(r); v=np.array([abs(a) for a in x.values()]); print('Loesung: Spalten',len(x),'max',v.max(),'Quantile',np.quantile(v,[.1,.5,.9,.99]),f'{time.time()-t:.0f}s'); pickle.dump(x,open('x_test.pkl','wb'))
