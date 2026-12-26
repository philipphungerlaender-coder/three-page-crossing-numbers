"""Exaktes Zertifikat (Flaggenkoordinaten) -> Tabellen in der Anordnung der Lean-Dateien: tab[(typ, w, muster)] = (Hauptzeilen, Korrekturzeilen), je Zeile Matrix (Luecken x Ziffern)."""
import pickle,sys,numpy as np
def gg(g,h,b): return 2*g+(0 if b else 1) if g==h else 6+2*g+(0 if h==(g+1)%3 else 1)
def index(t,lg,code):
    if t[:2] in ((3,2),(1,4)): return lg[0][0]-1,code
    (g1,t1),(g2,t2)=lg; d=[(code//3**(3-i))%3 for i in range(4)]
    if t1==0: a0,a1,b,c_=d; ga,gb,first=g1-1,g2-1,True
    else: b,a0,a1,c_=d; ga,gb,first=g2-1,g1-1,False
    return gg(ga,gb,first),27*a0+9*a1+3*b+c_
def tabellen(zert,B):
    T={}
    for q,b in enumerate(B['bl']):
        k=b['t'][:2]; ng,nd={(3,2):(5,27),(1,4):(5,81),(1,2):(12,81)}[k]; ix=np.array([ng_*nd+d for ng_,d in (index(b['t'],lg,code) for lg,code in b['flaggen'])]); out=[]
        for M in (zert['haupt'][q],zert['korr'][q]):
            X=np.zeros((len(M),ng*nd),np.int64); X[:,ix]=M; out.append(X)
        wort,tc=b['typ']; w={(0,0,0,1,1):0,(0,0,1,0,1):1}[wort] if k==(3,2) else 0; T[(k,w,tc)]=(out[0],out[1],ng,nd)
    return T
if __name__=="__main__":
    z=pickle.load(open(sys.argv[1],'rb')); B=pickle.load(open('b34.pkl','rb')); T=tabellen(z,B); pickle.dump(dict(A=z['A'],KS=z.get('KS',0),T=T),open(sys.argv[2],'wb')); print('Tabellen',len(T),'Hauptzeilen',sum(len(x[0]) for x in T.values()),'Korrekturzeilen',sum(len(x[1]) for x in T.values()),'Stuetze der Korrekturzeilen',np.quantile([ (r!=0).sum() for x in T.values() for r in x[1]],[0,.5,.9,1]))
