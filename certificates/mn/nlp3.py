"""wie nlp2.py, aber ohne die Einschraenkung auf das Komplement der KPS-Dichten und ohne die 19 Gleichungen. Aufruf: mu delta schritte raenge ausgabe [start]"""
import sys,os,time,pickle,numpy as np
from nlf import *
if __name__=="__main__":
    mu,delta=float(eval(sys.argv[1])),float(sys.argv[2]); schr=int(sys.argv[3]); rk=raenge(sys.argv[4]); aus=sys.argv[5]; start=sys.argv[6] if len(sys.argv)>6 else None
    E=lambda k,d:float(os.environ.get(k,d)); EPS=E('EPS','1e-6'); DEL=E('DELTA','1e-1'); CGN=int(E('CG','150')); TOL=E('TOL','1e-5'); HALT=E('HALT',str(delta*0.5)); op=Op(rk); rng=np.random.default_rng(int(E('SEED','0'))); t0=time.time(); ziel=mu+delta
    y=np.load(start); R=umrang(y['R'],y['rk'],rk,rng,E('SIG','1e-3'))
    def viol(R): return mv(op.sv(R,R))+ziel-c
    def F(v,rr): w=np.maximum(v,0); return 0.5*(w@w)+0.5*EPS*rr
    vi=viol(R); f=F(vi,R@R); print(f"Unbekannte {op.nR} Start f {f:.4e} max {vi.max():.4f} neg {(vi>0).sum()} |R|^2 {R@R:.2f}",flush=True)
    for it in range(schr):
        A=np.where(vi>0)[0]; sub=teil(A); w=vi[A]
        def H(d): return op.sr(mtv(mv(2*op.sv(R,d),sub),sub),R)+(EPS+DEL)*d
        b=-(op.sr(mtv(w,sub),R)+EPS*R); x=np.zeros(op.nR); r=b.copy(); p=r.copy(); rs=r@r; r0=rs; k=0
        while k<CGN and rs>TOL*r0:
            Hp=H(p); a=rs/(p@Hp); x+=a*p; r-=a*Hp; rn=r@r; p=r+rn/rs*p; rs=rn; k+=1
        u1=mv(2*op.sv(R,x)); u2=mv(op.sv(x,x)); rr,rx,xx=R@R,R@x,x@x; best=None
        for a in (3.0,2.0,1.4,1.0,0.7,0.5,0.35,0.25,0.18,0.12,0.08,0.05,0.03,0.015):
            v2=vi+a*u1+a*a*u2; f2=F(v2,rr+2*a*rx+a*a*xx)
            if best is None or f2<best[0]: best=(f2,a,v2)
        if best[0]<f: f,a,vi=best; R=R+a*x
        else: a=0; DEL*=10
        ww=vi-delta; neg=(ww>0).sum()
        print(f"it {it} {time.time()-t0:.0f}s a {a} f {f:.4e} max viol {ww.max():.3e} neg {neg} aktiv {len(A)} cg {k} |d| {np.sqrt(xx):.2f} |R|^2 {R@R:.2f} DEL {DEL:.0e}",flush=True)
        if it%5==4: np.savez(aus,R=R,rk=np.array(rk),mu=mu,delta=delta); vi=viol(R); f=F(vi,R@R)
        if neg==0 and ww.max()<=-HALT: break
        if a>=1.4: DEL=max(DEL/2.5,1e-7)
        elif a>=1: DEL=max(DEL/1.5,1e-7)
        elif a>=0.5: pass
        elif a: DEL*=2
    np.savez(aus,R=R,rk=np.array(rk),mu=mu,delta=delta); print("Ergebnis mu",mu,"max viol",ww.max(),"neg",neg,flush=True)
