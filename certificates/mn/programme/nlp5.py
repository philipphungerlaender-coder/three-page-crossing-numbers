"""LM mit niedrigem Rang im Raum ohne die Flaggendichten der KPS-Zeichnung: Q verschwindet dort, die 19 Konfigurationen mit positiver Dichte haben genau den Abstand 1/9-mu.
Aufruf: mu delta schritte raenge ausgabe [start]; Umgebung DELTA, SIG, SKAL, CG, TOL, GEW, HALT (Ende, sobald der groesste Verstoss hoechstens -HALT ist)"""
import sys,os,time,pickle,numpy as np
from nlf import *
from projektor import projektor,Proj
if __name__=="__main__":
    mu,delta=float(eval(sys.argv[1])),float(sys.argv[2]); schr=int(sys.argv[3]); rk=raenge(sys.argv[4]); aus=sys.argv[5]; start=sys.argv[6] if len(sys.argv)>6 else None
    E=lambda k,d:float(os.environ.get(k,d)); EPS=E('EPS','1e-6'); DEL=E('DELTA','1e-1'); CGN=int(E('CG','150')); TOL=E('TOL','1e-5'); GEW=E('GEW','10'); HALT=E('HALT',str(delta*0.5)); op=Op(rk); globals()['c']=c-np.load(os.environ['BASIS']) if 'BASIS' in os.environ else c; rng=np.random.default_rng(int(E('SEED','0'))); t0=time.time()
    PR=Proj(op,pickle.load(open(os.environ.get('UDATEI','U3.pkl'),'rb'))); tr=np.load(os.environ.get('TDATEI','T1.npy')); eq=np.zeros(N,bool); eq[tr]=True; gw=np.ones(N); gw[tr]=GEW; ziel=np.full(N,mu+delta); ziel[tr]=1/9
    if start: y=np.load(start); R=umrang(y['R'],y['rk'],rk,rng,E('SIG','1e-3'))
    else:
        R=rng.standard_normal(op.nR); q=op.sv(R,R); m=mv(q); R*=np.sqrt(E('SKAL','0.05')/np.abs(m).mean())
    R=PR(R)
    def viol(R): return mv(op.sv(R,R))+ziel-c
    AW=int(E('AW','0')); WMAX=E('WMAX','30')
    def F(v,rr): w=np.maximum(v,0)*gw; w[tr]=v[tr]*gw[tr]; return 0.5*(w@w)+0.5*EPS*rr
    vi=viol(R); f=F(vi,R@R); print(f"Unbekannte {op.nR} Start f {f:.4e} max {vi.max():.4f} neg {(vi>0).sum()} |R|^2 {R@R:.2f}",flush=True)
    for it in range(schr):
        A=np.where((vi>0)|eq)[0]; sub=teil(A); g2=gw[A]**2; w=vi[A]*g2
        def H(d): return PR(op.sr(mtv(g2*mv(2*op.sv(R,d),sub),sub),R))+(EPS+DEL)*d
        b=-(PR(op.sr(mtv(w,sub),R))+EPS*R); x=np.zeros(op.nR); r=b.copy(); p=r.copy(); rs=r@r; r0=rs; k=0
        while k<CGN and rs>TOL*r0:
            Hp=H(p); a=rs/(p@Hp); x+=a*p; r-=a*Hp; rn=r@r; p=r+rn/rs*p; rs=rn; k+=1
        u1=mv(2*op.sv(R,x)); u2=mv(op.sv(x,x)); rr,rx,xx=R@R,R@x,x@x; best=None
        for a in (3.0,2.0,1.4,1.0,0.7,0.5,0.35,0.25,0.18,0.12,0.08,0.05,0.03,0.015):
            v2=vi+a*u1+a*a*u2; f2=F(v2,rr+2*a*rx+a*a*xx)
            if best is None or f2<best[0]: best=(f2,a,v2)
        if best[0]<f: f,a,vi=best; R=R+a*x
        else: a=0; DEL*=10
        ww=vi-delta; ww[tr]=-9; neg=(ww>0).sum(); em=np.abs(vi[tr]).max()
        print(f"it {it} {time.time()-t0:.0f}s a {a} f {f:.4e} max viol {ww.max():.3e} neg {neg} eq {em:.1e} aktiv {len(A)} cg {k} |d| {np.sqrt(xx):.2f} |R|^2 {R@R:.2f} DEL {DEL:.0e}",flush=True)
        if it%5==4: R=PR(R); np.savez(aus,R=R,rk=np.array(rk),mu=mu,delta=delta); vi=viol(R); f=F(vi,R@R)
        if AW and it%AW==AW-1 and neg:
            m=ww.max(); g0=np.clip(np.maximum(ww,0)/m,0,1); gw=gw*(1+g0*E('AWF','0.5')); gw=1+(gw-1)*E('AWZ','0.97'); gw=np.minimum(gw,WMAX); gw[tr]=GEW; f=F(vi,R@R); print(f"  Gewichte: groesstes {gw[ww>-9].max():.2f}, ueber 1,5: {(gw>1.5).sum()-len(tr)}, f {f:.4e}",flush=True)
        if neg==0 and ww.max()<=-HALT and em<0.5*(1/9-mu): break
        if a>=1.4: DEL=max(DEL/2.5,1e-7)
        elif a>=1: DEL=max(DEL/1.5,1e-7)
        elif a>=0.5: pass
        elif a: DEL*=2
    np.savez(aus,R=R,rk=np.array(rk),mu=mu,delta=delta)
    print("Ergebnis mu",mu,"max viol",ww.max(),"neg",neg,"eq",em,flush=True)
