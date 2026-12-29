"""lean_drei.py fc.pkl Projekt : ein Zertifikat fuer n = 4, 5, 6 zugleich, Schranken 1, 8, 17, ohne lebende Wurzeln (Ordner BookCrossing/K8/Len/N456)"""
from lean_len import *
BB={4:1,5:8,6:17}
def zahlen(datei,bits=12,w=12):
    e=pickle.load(open(datei,"rb")); V,M,mu,u,qt,ix,X=runde(e,bits=bits,w=w); al=np.arange(n3); N=[]
    mi={n:9*10**18 for n in BB}
    for d in range(m):
        P=X@V[BILDER[:,d*n3+al]].transpose(1,0,2).reshape(n3,-1).T; G=np.stack([M*kost(d,np.full(n3,r),al).astype(np.int64)-mu*omega(d,np.full(n3,r),al) for r in REPS])-np.rint(P).astype(np.int64)
        for n in BB: mi[n]=min(mi[n],int((2*(n-1)*G-u*(qt[:,None]+qt[ORB][None])).min()))
    for n,B in BB.items():
        a=2*(n-1); l0=2*M*B//(n*(n-1)); W=2*a*M*B-a*l0*(n*n-n); assert W>=0; l1=l0+W//(n*a)+1; l2=l0+W//(n*(n-1)*a)+1; assert l2*a<=mi[n],(n,l2*a,mi[n]); N.append((n,B,a,l0,l1,l2))
    return dict(V=V.astype(np.int32),bits=bits,w=w,M=M,mu=mu,u=u,qt=qt),N
def alles3(datei,projekt,je2=12):
    Z,N=zahlen(datei); NS="BookCrossing.K8.Len.N456"; O="%s/BookCrossing/K8/Len/N456"%projekt; shutil.rmtree(O,ignore_errors=True); os.makedirs(O)
    # fc_text fuer eine Laenge, dann die Listen sup und num ersetzen
    n,B,a,l0,l1,l2=N[-1]; Zz=dict(Z,n=n,B=B,a=a,l0=l0,l1=l1,l2=l2); sup=[(x[2],1,l) for x in N for l in x[3:]]
    # groesste Schranken fuer die Stellenzahl
    D,C,b,K=fc_text(Zz,NS,sup); i=next(i for i,z in enumerate(C) if z.startswith("theorem num")); C[i:i+1]=["theorem num%d : FC.Num E %d %d %d 1 %d %d %d := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩"%x for x in [(n,n,B,a,l0,l1,l2) for n,B,a,l0,l1,l2 in N]]
    C[1]="/-! The certificate for all types, for lists of 4, 5 and 6 types. -/"; schreibe(O+"/Data.lean",D); schreibe(O+"/Cert.lean",C)
    kl3=np.minimum.reduce(BILD); fertig=set(); W=[]
    for i in range(NR):
        for c in (int(REPS[i]),int(REV[REPS[i]])):
            if int(kl3[c]) not in fertig: fertig.add(int(kl3[c])); W.append(c)
    W.sort(); jeW=9*2*(6*K*16+120)*6561*b/8; je=max(1,int((float(os.environ.get("GRR",1.9e9))-2.2e8)/(1.35*jeW))); T=lambda x: "(%d, 1, %d)"%(x[2],x[5]); zz=", ".join(T(x) for x in N); saetze=[W[i:i+je] for i in range(0,len(W),je)]; dat=[]
    for f in range(0,len(saetze),je2):
        nr=f//je2; z=["import %s.Cert"%NS,"namespace "+NS]+KOPF; teil=[]
        for i,w in enumerate(saetze[f:f+je2],start=f):
            z+=["def q%d : List RI := [%s].map fun c => ⟨c, [%s], []⟩"%(i,", ".join(map(str,w)),zz),"theorem r%d : E.rootsT (fun _ => []) q%d = true := by decide +kernel"%(i,i)]+["theorem g%d_%d : ∀ c, c ∈ q%d.map RI.c → FC.Gd E (%d, 1, %d) %d %d c := FC.gd_dead facts geo8 num%d r%d (by decide +kernel)"%(x[0],i,i,x[2],x[3],x[0],x[1],x[0],i) for x in N]; teil.append(i)
        z+=["/-- the page functions of the roots in this file -/","def R%d : List Nat := %s"%(nr," ++ (".join("q%d.map RI.c"%i for i in teil)+")"*(len(teil)-1))]+["theorem G%d_%d : ∀ c, c ∈ R%d → FC.Gd E (%d, 1, %d) %d %d c := %s"%(x[0],nr,nr,x[2],x[3],x[0],x[1],"".join("mem_app g%d_%d ("%(x[0],i) for i in teil[:-1])+"g%d_%d"%(x[0],teil[-1])+")"*(len(teil)-1)) for x in N]+["end "+NS]; schreibe(O+"/R%d.lean"%nr,z); dat.append(nr)
    s=["import %s.R%d"%(NS,i) for i in dat]+["/-! Lists of 4, 5 and 6 types that miss a part of every cluster have more than 1, 8 and 17 crossings. -/","namespace "+NS]+KOPF+["def R : List Nat := %s"%(" ++ (".join("R%d"%i for i in dat)+")"*(len(dat)-1)),"theorem cov : FC.coverT E R = true := by decide +kernel"]
    for x in N: s+=["theorem all%d (T : List (Ty 8)) (hT : MissL opt T) (hl : T.length = %d) : %d < pairs (fun x y => (Ty.co x y : Int)) T :="%(x[0],x[0],x[1]),"  FC.all_lists (C := E) (R := R) facts clu opt3 num%d cov (%s) T hT hl"%(x[0],"".join("mem_app G%d_%d ("%(x[0],i) for i in dat[:-1])+"G%d_%d"%(x[0],dat[-1])+")"*(len(dat)-1))]
    schreibe(O+"/All.lean",s+["end "+NS]); print("Saetze",len(saetze),"zu je",je,"b",b,"K",K,"Dateien",len(dat),"%.2f MB"%(sum(os.path.getsize(O+"/"+f) for f in os.listdir(O))/1e6))
if __name__=="__main__": alles3(sys.argv[1],sys.argv[2])
