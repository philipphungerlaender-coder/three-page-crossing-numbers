"""K_{5,8}: Zertifikate mit fester Wurzel fuer Listen aus acht Typen, je Bahn der Folgen eines (Aufruf: python3 fuenf.py suche; python3 fuenf.py lean Projekt)"""
from itertools import permutations
from basis import *
from lean_len import weit, bitl
def cmat(m):
    n3=3**m; dig=(np.arange(n3)[:,None]//3**np.arange(m))%3; NT=m*n3
    def w(d,F,Hh):
        # Kreuzungen (0,f),(d,h): Kanten i von x (Luecke 0) und j von y (Luecke d)
        X=np.zeros((m,m),int)
        for i in range(m):
            for j in range(m):
                k=(d+j)%m
                if i!=k and ((i>=d)!=(k<i)): X[i,j]=1
        out=np.zeros((n3,n3),int)
        for p in range(3): out+=(dig==p).astype(int)@X@(dig==p).astype(int).T
        return out
    return w,n3,dig,NT
def matrix(m):
    """relativ: Folge relativ zur eigenen Luecke"""
    w,n3,dig,NT=cmat(m); W=[w(d,None,None) for d in range(m)]; W[0]=np.minimum(W[0],W[0].T); C=np.zeros((NT,NT),np.uint8)
    for a in range(m):
        for b in range(m): C[a*n3:(a+1)*n3,b*n3:(b+1)*n3]=W[(b-a)%m]
    assert (C==C.T).all(); return C
def bahnen(m):
    n3=3**m; dig=(np.arange(n3)[:,None]//3**np.arange(m))%3; pw=3**np.arange(m); ges={}; reps=[]
    for f in range(n3):
        d=dig[f]; k=min(int((np.array(p)[e]*pw).sum()) for p in permutations(range(3)) for e in (d,d[::-1]))
        if k not in ges: ges[k]=[]; reps.append(k)
        ges[k].append(f)
    return reps,ges
m=5; n3=243; NT=1215; n=8; Bc=10; C=matrix(m); reps,ges=bahnen(m)
def loese(r,rangs=(6,8,10,12,16),zeit=20):
    C0=C[r].astype(float)
    for rg in rangs:
        z=None
        for vi,ra,gu in ((9.5,2e-4,5e-5),(10.2,2e-4,1e-4),(10.2,3e-3,1.5e-3),(10.2,8e-3,4e-3)):
            ok,z2,mi=msolve(np.arange(NT),[n],rg,z=z,zeit=zeit,laut=0,C=C,vs=[vi],C0=C0,geduld=6,rand=ra,gut=gu)
            if ok or (vi>10 and mi[0]>1e-4): z=z2; best=(rg,vi,ra,float(mi[0]))
            if not ok: break
        if vi>10 and best[1]>10 and ra>2e-4: return z,best
    raise SystemExit("offen: %d"%r)
def runde(z,r,bits,hb):
    U,u0=np.asarray(z[0],float),np.asarray(z[1],float)[0]; w,Q=np.linalg.eigh(U.T@U); Q=Q[:,::-1]; U=U@Q; u0=u0@Q; sg=2.0**bits; X=np.rint(U*sg).astype(np.int64); a=np.rint(u0*sg).astype(np.int64); K=4**bits; ja=(X!=0).any(0); X,a=X[:,ja],a[ja]; n1=n-1; C0=C[r].astype(np.int64)
    Gab=int((a*a).sum()); B=(2*K*Bc+Gab)//n1+1; assert 2*K*Bc+Gab<B*n1; h=-((-((X*X).sum(1)+2*(X@a)+B-2*K*C0))//(2*(n1-1))); q=2**hb; h=-((-h)//q)*q; S=K*C.astype(np.int64)-X@X.T-h[:,None]-h[None]
    return dict(X=X,a=a,h=h,B=B,K=K,n1=n1,hb=hb,mi=int(S.min())/K)
def suche():
    t0=time.time(); aus=[]
    for r in reps:
        z,b=loese(r); 
        for bi in range(5,16):
            e=None
            for hb in range(max(0,2*bi-6),max(-1,2*bi-14),-1):
                e=runde(z,r,bi,hb)
                if e["mi"]>=0: break
            if e["mi"]>=0: break
        else: raise SystemExit("Runden gelingt nicht")
        aus.append((r,e)); print(r,b,"Bits",bi,"hb",e["hb"],"Schlupf %.4f"%e["mi"],"Rang",e["X"].shape[1],"%.0f s"%(time.time()-t0),flush=True)
    pickle.dump(aus,open("fuenf.pkl","wb"))
WRD=[[],[True],[False],[True,False],[False,True],[True,False,True]]
def schreibe(p,z): open(p,"w",encoding="utf-8").write("\n".join(z)+"\n")
def act_tab(w,x):
    # act [true]: 0<->1, act [false]: 1<->2 (wird in Lean geprueft)
    for b in w: x={True:{0:1,1:0,2:2},False:{0:0,1:2,2:1}}[b][x]
    return x
def cert(j,r,e):
    X,a,h=e["X"],e["a"],e["h"]; N=NT; q=2**e["hb"]; oh=max(0,-int(h.min())); oh=-(-oh//q)*q; H=(h+oh)//q; S=int(H.max())*q; G=[]
    for k in range(X.shape[1]): o=max(0,-int(X[:,k].min())); G.append((1,o,bitl(int(X[:,k].max())+o),X[:,k]+o,int(a[k]),int(a[k])))
    gb=sum(ge*o*2**v for ge,o,v,_,_,_ in G); c2=sum(ge*o*o for ge,o,_,_,_,_ in G); lc=[(ge*(a_+b_-2*o),v) for ge,o,v,_,a_,b_ in G]; pb=sum(z*2**v for z,v in lc if z>0); nb=-sum(z*2**v for z,v in lc if z<0); ges=sum(ge*4**v for ge,_,v,_,_,_ in G)
    t=max(bitl(max((e["K"]+1)*25+2*gb+2*(S+oh),ges+3*S+c2))+1,bitl(pb)+1,bitl(nb)+1)
    return ["noncomputable def l%d : Loc5 where"%j,"  n := %d"%e["n1"],"  N := %d"%N,"  t := %d"%t,"  K := %d"%e["K"],"  k := 0","  B := %d"%e["B"],"  E := E5","  O := [0, 243, 486, 729, 972]","  T := 0","  H := Nat.mul %d (%s)"%(q,weit(bitl(int(H.max())),t,H)),"  oh := %d"%oh,"  S := %d"%S,
        "  G := ["+",\n    ".join("⟨%d, %d, %d, %s, %d, %d⟩"%(ge,o,v,weit(v,t,x),a_,b_) for ge,o,v,x,a_,b_ in G)+"]","  P := []","  u := 0",
        "theorem ok%d : Good l%d %d := ⟨Loc5.okD_sound (by decide +kernel), rfl, rfl, rfl, rfl, by decide +kernel⟩"%(j,j,r)]
def lean(projekt):
    aus=pickle.load(open("fuenf.pkl","rb")); O="%s/BookCrossing/K5/Eight"%projekt; os.makedirs(O,exist_ok=True); KOPF=["open BookCrossing BookCrossing.Check BookCrossing.Cyclic BookCrossing.Cyclic.Five","set_option Elab.async false",""]
    z=["import BookCrossing.K5.Eight.Base","/-! Certificates for lists of eight types of `K_{5,8}`, one for every page function of the root up to exchanges of pages and the reflection. -/","namespace BookCrossing.K5.Eight"]+KOPF
    for j,(r,e) in enumerate(aus): z+=cert(j,r,e)
    z+=["/-- the certificates with the page functions of their roots -/","noncomputable def certs : List (Nat × Loc5) := [%s]"%", ".join("(%d, l%d)"%(r,j) for j,(r,e) in enumerate(aus)),
        "theorem certs_ok : ∀ p, p ∈ certs → Good p.2 p.1 := by","  intro p hp","  simp only [certs, List.mem_cons, List.not_mem_nil, or_false] at hp","  rcases hp with "+" | ".join(["rfl"]*len(aus))]+["  · exact ok%d"%j for j in range(len(aus))]
    # Tabelle: je Folge (Nummer des Zertifikats, Nummer des Worts, gespiegelt)
    rs=[r for r,_ in aus]; T=[]
    for c in range(n3):
        d=[(c//3**i)%3 for i in range(m)]
        for w in range(6):
            for mi in (0,1):
                f=[act_tab(WRD[w],x) for x in (d[::-1] if mi else d)]; k=sum(x*3**i for i,x in enumerate(f))
                if k in rs: T.append((rs.index(k),w,mi)); break
            else: continue
            break
        else: raise SystemExit("Folge %d"%c)
    z+=["/-- for every page function the number of the certificate, the word of the exchanges and whether the list is reflected -/","def rt : List (Nat × Nat × Bool) := [%s]"%", ".join("(%d, %d, %s)"%(a,b,"true" if c else "false") for a,b,c in T),"end BookCrossing.K5.Eight"]
    schreibe(O+"/Data.lean",z)
    print(os.path.getsize(O+"/Data.lean")/1e3,"kB")
if __name__ == "__main__": suche() if sys.argv[1] == "suche" else lean(sys.argv[2])
