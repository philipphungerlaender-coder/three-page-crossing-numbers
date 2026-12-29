"""lean_len.py k12.pkl Projekt : Lean-Dateien fuer eine Laenge (Ordner BookCrossing/K8/Len/N<n>)"""
import shutil
from basis import *
bitl=lambda x: max(1,int(x).bit_length())
KOPF=["open BookCrossing BookCrossing.Check BookCrossing.Cyclic","set_option Elab.async false",""]
def runde_menge(L, z, n, Bc, bits=13, hb=10, wurzel=None, A=None, k=None, nu=None, pr=None):
    """K = 4^bits, h ist ein Vielfaches von 2^hb. Mit Wurzel r: n - 1 uebrige Typen, Kreuzungen mit r kommen dazu. Schnitte: Zeilen von A mit k und Gewicht nu. pr = (Anzeiger, lambda, k): mindestens k Elemente im Anzeiger"""
    U,u0=np.asarray(z[0],float),np.asarray(z[1],float)[0]; w,Q=np.linalg.eigh(U.T@U); Q=Q[:,::-1]; U=U@Q; u0=u0@Q; sg=2.0**bits; X=np.rint(U*sg).astype(np.int64); a=np.rint(u0*sg).astype(np.int64); K=4**bits
    ja=(X!=0).any(0); X,a=X[:,ja],a[ja]; n1=n if wurzel is None else n-1; C0=np.zeros(len(L),np.int64) if wurzel is None else cm([wurzel],L)[0].astype(np.int64); cu=[] if A is None else [(int(round(p*K)),np.rint(x).astype(np.int64),int(l)) for x,l,p in zip(A,k,nu) if round(p*K)>0]; Gab=int((a*a).sum())+sum(g*l*(l+1) for g,x,l in cu); B=(2*K*Bc+Gab)//n1+1; assert 2*K*Bc+Gab<B*n1; pa=la=np.zeros(len(L),np.int64); pk=0
    prs=[] if pr is None else pr if isinstance(pr,list) else [pr]; prs=[(np.asarray(p,np.int64),np.floor(np.asarray(l)*K).astype(np.int64)//2**hb*2**hb,int(k_)) for p,l,k_ in prs]
    h=-((-((X*X).sum(1)+2*(X@a)+sum((g*(x*x-(2*l+1)*x) for g,x,l in cu),np.zeros(len(L),np.int64))+sum((2*(p-k_)*l for p,l,k_ in prs),np.zeros(len(L),np.int64))+B-2*K*C0))//(2*(n1-1))); q=2**hb; h=-((-h)//q)*q; Xf=X.astype(float); assert (np.abs(Xf)**2).sum(1).max()<2**52
    mi=1<<62; C=cm(L,L)
    for i in range(0,len(L),500):
        S=K*C[i:i+500].astype(np.int64)-np.rint(Xf[i:i+500]@Xf.T).astype(np.int64)-h[i:i+500,None]-h[None]
        for g,x,l in cu: S-=g*np.outer(x[i:i+500],x)
        for p,l,k_ in prs: S-=np.outer(p[i:i+500],l)+np.outer(l[i:i+500],p)
        mi=min(mi,int(S.min()))
    lo,hi=X.min(0),X.max(0); vb=[int(hi[k]-lo[k]).bit_length() for k in range(X.shape[1])]; hv=int((h.max()-h.min())//q).bit_length()
    return dict(L=L,X=X,a=a,h=h,B=B,K=K,n1=n1,hb=hb,Bc=Bc,mi=mi/K,vb=vb,hv=hv,wurzel=wurzel,cu=cu,pr=prs or None)
def zahl_v(X,v):
    """Ziffern mit v Bits, erste Ziffer unten"""
    b=np.zeros(len(X)*v,np.uint8); X=np.asarray(X,dtype=np.uint64)
    for i in range(v): b[i::v]=((X>>np.uint64(i))&np.uint64(1)).astype(np.uint8)
    return "0x%x"%int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")
def weit(v,t,X): return "wide2 %d %d %d 0 %s"%(v,t,max(1,(len(X)-1).bit_length()),zahl_v(X,v))
def menge_text(name,e,Et=None):
    L=e["L"]; N=len(L); g,f=np.divmod(L,n3); E=[[int(c) for c in f[g==k]] for k in range(8)]; O=[int((g<k).sum()) for k in range(8)]; X,a,h=e["X"],e["a"],e["h"]; q=2**e["hb"]; oh=max(0,-int(h.min())); oh=-(-oh//q)*q; H=(h+oh)//q; S=int(H.max())*q; G=[]
    for k in range(X.shape[1]): o=max(0,-int(X[:,k].min())); v=bitl(int(X[:,k].max())+o); G.append((1,o,v,X[:,k]+o,int(a[k]),int(a[k])))
    for ge,x,l in e["cu"]: o=max(0,-int(x.min())); G.append((ge,o,bitl(int(x.max())+o),x+o,-l,-l-1))
    gb=sum(ge*o*2**v for ge,o,v,_,_,_ in G); c2=sum(ge*o*o for ge,o,_,_,_,_ in G); lc=[(ge*(a_+b_-2*o),v) for ge,o,v,_,a_,b_ in G]; pb=sum(z*2**v for z,v in lc if z>0); nb=-sum(z*2**v for z,v in lc if z<0); ges=sum(ge*4**v for ge,_,v,_,_,_ in G); u=0; P=e.get("pr")
    if P is not None: u=max(bitl(int(l.max())) for _,l,_ in P); ges+=len(P)*2**(u+1); nb+=sum(2*k_*2**u for _,_,k_ in P)
    t=max(bitl(max((e["K"]+1)*64+2*gb+2*(S+oh),ges+3*S+c2))+1,bitl(pb)+1,bitl(nb)+1); e["t"]=t
    return ["noncomputable def %s : LocC where"%name,"  n := %d"%e["n1"],"  N := %d"%N,"  t := %d"%t,"  K := %d"%e["K"],"  k := 0","  B := %d"%e["B"],"  E := %s"%(E if Et is None else Et),"  O := %s"%O,"  T := 0","  H := Nat.mul %d (%s)"%(q,weit(bitl(int(H.max())),t,H)),"  oh := %d"%oh,"  S := %d"%S,
        "  G := ["+",\n    ".join("⟨%d, %d, %d, %s, %d, %d⟩"%(ge,o,v,weit(v,t,x),a_,b_) for ge,o,v,x,a_,b_ in G)+"]","  P := [%s]"%",\n    ".join("⟨%s, Nat.mul %d (%s), %d⟩"%(weit(1,t,p),q,weit(bitl(int(l.max())//q),t,l//q),k_) for p,l,k_ in P or []),"  u := %d"%u]
def mem(k): return "("+".tail _ ("*k+".head _"+")"*k+")"
def pruef_text(j,e,grenze):
    """Pruefung in Stuecken, damit der Speicher reicht; grenze in Byte"""
    N=len(e["L"]); r=e["X"].shape[1]+len(e["cu"])+2*len(e["pr"] or []); je=max(60,int(grenze/(2*(r+14)*(N*e["t"]/8)))); g=e["L"]//n3; le=[int((g==d).sum()) for d in range(8)]; w=e["wurzel"]; teile=[[]]; frei=je
    for d in range(8):
        a=0
        while a<le[d]:
            if frei==0: teile.append([]); frei=je
            z=min(frei,le[d]-a); teile[-1].append((d,a,z)); a+=z; frei-=z
    j=str(j); nm="s"+j; ziel="%s.OkS"%nm if w is None else "%s.Ok %d"%(nm,w%n3); R=(lambda T: "%s.okSR %s"%(nm,T)) if w is None else (lambda T: "%s.okR %d %s"%(nm,w%n3,T)); alle=[x for T in teile for x in T]; zeig=lambda x: next((i,T.index(x)) for i,T in enumerate(teile) if x in T)
    return ["theorem e%s : %s.factD = true := by decide +kernel"%(j,nm)]+["theorem c%s_%d : %s = true := by decide +kernel"%(j,i,R(T)) for i,T in enumerate(teile)]+[("theorem c%s : %s := LocC.okSR_sound (Pa := %s) rfl e%s (by decide +kernel) fun q h => by" if w is None else "theorem c%s : %s := LocC.okR_sound (Pa := %s) e%s (by decide +kernel) fun q h => by")%(j,ziel,alle,j),
        "  simp only [List.mem_cons, List.not_mem_nil, or_false] at h","  rcases h with "+" | ".join(["rfl"]*len(alle))]+["  · exact ⟨_, %s, c%s_%d⟩"%(mem(zeig(x)[1]),j,zeig(x)[0]) for x in alle]
def schreibe(p,z): open(p,"w",encoding="utf-8").write("\n".join(z)+"\n")
def gerundet(x,n,Bc,bits,wurzel):
    for bi in range(*bits):
        e=runde_menge(x["L"],x["z"],n,Bc,bi,hb=max(0,2*bi-14),wurzel=wurzel,A=x.get("A"),k=x.get("k"),nu=x.get("nu"),pr=x.get("pr"))
        if e["mi"]>=0: return bi,e
    raise SystemExit("Runden gelingt nicht: %d Typen, %.6f"%(len(x["L"]),e["mi"]))
def zsatz(nm,Bc): return "theorem z%s : 2 * (s%s.K * (%d : Int)) + lsum (fun r : BookCrossing.Cyclic.LC => (r.g : Int) * (r.a * r.b)) s%s.G < s%s.B * s%s.n := by decide +kernel"%(nm,nm,Bc,nm,nm,nm)
def bedingungen(T,n,M,weg=()):
    """Blaetter eines Fallbaums mit ihren Bedingungen (Menge, Komplement, mindestens k); M: verschiedene Mengen"""
    if isinstance(T,int): return [(T,weg)]
    A=np.asarray(T[0],bool); a=next((i for i,b in enumerate(M) if (b==A).all()),len(M))
    if a==len(M): M.append(A)
    return bedingungen(T[2],n,M,weg+((a,True,n-1-T[1]),))+bedingungen(T[3],n,M,weg+((a,False,T[1]+1),))
def folgen(L,A):
    g,f=np.divmod(L[A],n3); return [[int(c) for c in f[g==k]] for k in range(8)]
def baum_datei(O,NS,j,x,n,Bc,grenze,bits=(10,20)):
    """eine Wurzel mit mehreren Faellen: in jedem Fall eigenes Zertifikat fuer dieselbe Liste, mit den Bedingungen des Falls"""
    M=[]; F=bedingungen(x["baum"],n,M); L,w=x["L"],x["wurzel"]; info=[]; txt=["/-- the types that can occur in the lists -/","noncomputable def t%d : List (List Nat) := %s"%(j,folgen(L,np.ones(len(L),bool))),"/-! the sets in the case distinction -/"]+["noncomputable def m%d_%d : List (List Nat) := %s"%(j,a,folgen(L,A)) for a,A in enumerate(M)]
    for i,weg in F:
        y=x["blaetter"][i]; nm="%d"%j if i==0 else "%dk%d"%(j,i); assert len(y["pr"])==len(weg)
        for (a,neg,k),(A,_,k2) in zip(weg,y["pr"]): assert k==k2 and (np.asarray(A,bool)==(~M[a] if neg else M[a])).all()
        bi,e=gerundet(y,n,Bc,bits,w); txt+=menge_text("s"+nm,e,"t%d"%j)+pruef_text(nm,e,grenze)+[zsatz(nm,Bc),"theorem k%s : s%s.cnT [%s] = true := by decide +kernel"%(nm,nm,", ".join("(m%d_%d, %s)"%(j,a,"true" if neg else "false") for a,neg,_ in weg))]; info.append((len(L),e["X"].shape[1],bi,sum(e["vb"])+e["hv"],round(e["mi"],6),"Wurzel, %d Schnitte, %d Bedingungen"%(len(e["cu"]),len(weg))))
    schreibe(O+"/S%d.lean"%j,["import BookCrossing.K8.Len.Base","import BookCrossing.Cyclic.RootCases","/-! A set of %d types: every list of %d types with the root %d whose other types belong to the set has more than %d crossings. There are %d cases. -/"%(len(L),n,w,Bc,len(F)),"namespace "+NS]+KOPF+txt+["end "+NS]); return tuple(info)
def baum_text(j,x,n,mi):
    M=[]; F=dict(bedingungen(x["baum"],n,M))
    def blatt_(i,hs):
        nm="%d"%j if i==0 else "%dk%d"%(j,i); hj="hJ" if i==0 else "(fun y hy => by rw [LocC.El_congr (L := s%d) (L' := s%s) rfl]; exact hJ y hy)"%(j,nm)
        return "LocC.root_cnt geo8 refl8 c%s (Q := [%s]) rfl rfl k%s %s x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z%s %s (%scntP_nil%s)"%(nm,", ".join("(m%d_%d, %s)"%(j,a,"true" if neg else "false") for a,neg,_ in F[i]),nm,mi,nm,hj,"".join("cntP_cons %s ("%h for h in hs),")"*len(hs))
    def geh(T,hs,ein):
        if isinstance(T,int): return blatt_(T,hs)
        A=np.asarray(T[0],bool); a=next(i for i,b in enumerate(M) if (b==A).all()); h="h%d"%(len(hs)+1)
        return "(cnQ_split %s m%d_%d %d %d x J hl (by decide)).elim\n%s(fun %s => %s)\n%s(fun %s => %s)"%(mi,j,a,T[1],n-1-T[1],ein,h,geh(T[2],hs+[h],ein+"  "),ein,h,geh(T[3],hs+[h],ein+"  "))
    return geh(x["baum"],[],"      ")
def menge_datei(O,NS,j,x,n,Bc,grenze,bits=(10,20)):
    if x.get("baum") is not None: return baum_datei(O,NS,j,x,n,Bc,grenze,bits)
    w=x.get("wurzel"); kette=x.get("kette"); art="every list of %d types of the set has more than %d crossings"%(n,Bc) if w is None else "every list of %d types with the root %d whose other types belong to the set has more than %d crossings"%(n,w,Bc); txt=[]; info=[]
    for i,y in enumerate(kette or [x]):
        nm="%d"%j if i==0 else "%dk%d"%(j,i); bi,e=gerundet(y,n,Bc,bits,w); txt+=menge_text("s"+nm,e)+pruef_text(nm,e,grenze)+[zsatz(nm,Bc)]; info.append((len(e["L"]),e["X"].shape[1],bi,sum(e["vb"])+e["hv"],round(e["mi"],6),"" if w is None else "Wurzel, %d Schnitte"%len(e["cu"])))
    if kette: txt+=["theorem d%d_%d : s%s.spT s%dk%d (s%s.P.headD ⟨0, 0, 0⟩) = true := by decide +kernel"%(j,i,"%d"%j if i==0 else "%dk%d"%(j,i),j,i+1,"%d"%j if i==0 else "%dk%d"%(j,i)) for i in range(len(kette)-1)]
    schreibe(O+"/S%d.lean"%j,["import BookCrossing.K8.Len.Base"]+(["import BookCrossing.Cyclic.RootSplit"] if kette else [])+["/-! A set of %d types: %s. -/"%(len(x["L"]),art),"namespace "+NS]+KOPF+txt+["end "+NS]); return info[0] if len(info)==1 else tuple(info)
def fc_text(Z,NS,sup=None):
    V,v,w,M,mu,u,n=Z["V"],Z["bits"],Z["w"],Z["M"],Z["mu"],Z["u"],Z["n"]; K=V.shape[1]; o=2**(v-1); a=Z["a"]; sup=sup or [(a,1,Z["l0"]),(a,1,Z["l1"]),(a,1,Z["l2"])]; L=2*K*8; Zm=M*64+2*o*6*L*2**v; J=6*L*o*o; c=8
    while not (all(a_*Zm<2**c and a_*(J+l)+2*e*u*2**w<=2**c for a_,e,l in sup) and 6*L*4**v<2**(c+1) and Zm<2**(c+1)): c+=1
    c=max(c,3*v-1,3*w-1); b=c+1; qf=Z["qt"][ORB]
    d=["import BookCrossing.K8.Len.Base","/-! Tables of a certificate for all types: %d functions, %d bits for every value. -/"%(K,v),"namespace "+NS,""]
    for k in range(K):
        d.append("def f%d : Nat → Nat"%k)
        for g in range(8): d.append("  | %s => %s"%(str(g) if g<7 else "_",zahl_v(V[g*n3:(g+1)*n3,k]+o,v)))
    d+=["def qs : Nat := "+zahl_v(qf,w),"end "+NS]
    fam=", ".join("w1 %d %d f%d, w2 %d %d f%d"%(v,b,k,v,b,k) for k in range(K))
    s=["import %s.Data"%NS,"/-! The certificate for all types, for lists of %d types. -/"%n,"namespace "+NS]+KOPF+["noncomputable def E : FC where","  k := 5","  c := %d"%c,"  v := %d"%v,"  M := %d"%M,"  mu := %d"%mu,"  fam := [%s]"%fam,"  u := %d"%u,"  w := %d"%w,"  qt := wideB %d %d 13 0 qs"%(w,b),"  opt := opt","  sup := [%s]"%", ".join(map(str,sup)),
        "theorem cap : E.Cap where"]+["  %s := by decide +kernel"%f for f in ("v0","vb","wb","n1","n2","n3","n4","n5")]+["theorem facts : E.Facts where","  k2 := by decide +kernel","  cap := cap"]+["  %s := by decide +kernel"%f for f in ("geo","q1","q2","closed","opt","mask")]+["theorem num : FC.Num E %d %d %d 1 %d %d %d := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩"%(n,Z["B"],a,Z["l0"],Z["l1"],Z["l2"]),"end "+NS]
    return d,s,b,K
def kette_text(j,l,mi):
    nm=lambda i: "%d"%j if i==0 else "%dk%d"%(j,i); t="LocC.root_case geo8 refl8 c%s rfl rfl %s x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z%s hJ"%(nm(l-1),mi,nm(l-1))
    for i in range(l-2,-1,-1): t="LocC.root_split geo8 refl8 c%s (L' := s%s) rfl rfl rfl d%d_%d %s x J (hx.trans (by decide +kernel)) (Nat.succ.inj hl) z%s hJ fun hJ => %s"%(nm(i),nm(i+1),j,i,mi,nm(i),t)
    return t
def eintraege(d,mengen):
    """je Folge bis auf Seitentausch ein Eintrag: tote Wurzeln {None: [c]}, sonst {(Menge, gespiegelt): [(c, Luecke)]}"""
    kl3=np.minimum.reduce(BILD); zu={}; aus={}; fertig=set()
    for j,x in enumerate(mengen):
        for i,h in x["wurzeln"].items(): zu[i]=(j,h)
    def dazu(key,c,g):
        k=int(kl3[c])
        if k not in fertig: fertig.add(k); aus.setdefault(key,[]).append((int(c),int(g)))
    for i in range(NR):
        r=int(REPS[i])
        if i not in zu: dazu(None,r,0); dazu(None,int(REV[r]),0); continue
        j,h=zu[i]; x=mengen[j]
        if x.get("wurzel") is not None: assert x["wurzel"]==r; dazu((j,0),r,0); dazu((j,1),int(REV[r]),0); continue
        p,rest=divmod(h,2*m); ref,t=divmod(rest,m); f=int(BILD[p][r]); f2=int(REV[f]); L=x["L"]
        for c,mi,g in ([(f,0,t),(f2,1,(-t)%8)] if ref==0 else [(f,1,(-t)%8),(f2,0,t)]):
            z=(g if mi==0 else (-g)%8)*n3+(c if mi==0 else int(REV[c])); assert L[np.searchsorted(L,z)]==z; dazu((j,mi),c,g)
    assert len(fertig)==len(set(map(int,kl3))); return aus
def alles(d,projekt,grenze=9e8,ms=None):
    Z=d["Z"]; n=Z["n"]; Bc=Z["B"]; NS="BookCrossing.K8.Len.N%d"%n; O="%s/BookCrossing/K8/Len/N%d"%(projekt,n); shutil.rmtree(O,ignore_errors=True); os.makedirs(O); mengen=d["mengen"]; assert all(x["ok"] for x in mengen)
    D,C,b,K=fc_text(Z,NS); schreibe(O+"/Data.lean",D); schreibe(O+"/Cert.lean",C); st=[menge_datei(O,NS,j,x,n,Bc,grenze) for j,x in enumerate(mengen)]
    aus=eintraege(d,mengen); jeW=2.0*(6*K*16+9*30+500)*6561*b/8*9/9; jeW=9*2*(6*K*16+80)*6561*b/8; grund=2.2e8; je=max(1,int((float(os.environ.get("GRR",1.9e9))-grund)/(1.35*jeW))); a=Z["a"]; T=lambda x: "(%d, 1, %d)"%(a,Z[x]); saetze=[]
    for key,W in aus.items():
        W=sorted(W); w=mengen[key[0]].get("wurzel") if key is not None else None
        for i in range(0,len(W),je): saetze.append((key,W[i:i+je],w))
    dat=[]; je2=12
    for f in range(0,len(saetze),je2):
        nr=f//je2; q=saetze[f:f+je2]; z=["import %s.Cert"%NS]+sorted({"import %s.S%d"%(NS,k[0]) for k,_,_ in q if k is not None})+["namespace "+NS]+KOPF; teil=[]
        for i,(key,W,w) in enumerate(q,start=f):
            if key is None:
                z+=["def q%d : List RI := [%s]"%(i,", ".join("⟨%d, [%s], []⟩"%(c,T("l2")) for c,g in W)),"theorem r%d : E.rootsT (fun _ => []) q%d = true := by decide +kernel"%(i,i),"theorem g%d : ∀ c, c ∈ q%d.map RI.c → FC.Gd E %s %d %d c := FC.gd_dead facts geo8 num r%d (by decide +kernel)"%(i,i,T("l0"),n,Bc,i)]
            else:
                j,mi=key; El="(s%d.El %s)"%(j,"true" if mi else "false"); z+=["def q%d : List RI := [%s]"%(i,", ".join("⟨%d, [%s], [(%s, %d)]⟩"%(c,T("l0"),T("l1"),g) for c,g in W)),"theorem r%d : E.rootsT %s q%d = true := by decide +kernel"%(i,El,i)]
                if w is None: z.append("theorem g%d : ∀ c, c ∈ q%d.map RI.c → FC.Gd E %s %d %d c := FC.gd_set facts geo8 num r%d (by decide +kernel) fun x T hl hT => LocC.set_case geo8 refl8 c%d %s x T hl z%d hT"%(i,i,T("l0"),n,Bc,i,j,"true" if mi else "false",j))
                else: assert len(W)==1; z.append("theorem g%d : ∀ c, c ∈ q%d.map RI.c → FC.Gd E %s %d %d c := fun c hc => by\n  obtain rfl : c = %d := by simpa [q%d] using hc\n  exact FC.gd_root (r := ⟨%d, [%s], [(%s, 0)]⟩) (g := 0) facts geo8 num (by decide) (List.mem_singleton.mpr rfl) r%d (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) fun x J hx hl hJ =>\n    have hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ s%d.El %s (dist x y) := fun y hy => by have := hJ y hy; rwa [Nat.zero_add, Nat.mod_eq_of_lt (dist_lt x y)] at this\n    %s"%(i,i,T("l0"),n,Bc,W[0][0],i,W[0][0],T("l0"),T("l1"),i,j,"true" if mi else "false",kette_text(j,len(mengen[j].get("kette") or [0]),"true" if mi else "false") if mengen[j].get("baum") is None else baum_text(j,mengen[j],n,"true" if mi else "false")))
            teil.append(i)
        z+=["/-- the page functions of the roots in this file -/","def R%d : List Nat := %s"%(nr," ++ (".join("q%d.map RI.c"%i for i in teil)+")"*(len(teil)-1)),"theorem G%d : ∀ c, c ∈ R%d → FC.Gd E %s %d %d c := %s"%(nr,nr,T("l0"),n,Bc,"".join("mem_app g%d ("%i for i in teil[:-1])+"g%d"%teil[-1]+")"*(len(teil)-1)),"end "+NS]
        schreibe(O+"/R%d.lean"%nr,z); dat.append(nr)
    s=["import %s.R%d"%(NS,i) for i in dat]+["/-! All lists of %d types that miss a part of every cluster have more than %d crossings. -/"%(n,Bc),"namespace "+NS]+KOPF+["def R : List Nat := %s"%(" ++ (".join("R%d"%i for i in dat)+")"*(len(dat)-1)),
        "theorem all (T : List (Ty 8)) (hT : MissL opt T) (hl : T.length = %d) : %d < pairs (fun x y => (Ty.co x y : Int)) T :="%(n,Bc),"  FC.all_lists (C := E) (R := R) facts clu opt3 num (by decide +kernel) (%s) T hT hl"%("".join("mem_app G%d ("%i for i in dat[:-1])+"G%d"%dat[-1]+")"*(len(dat)-1)),"end "+NS]
    schreibe(O+"/All.lean",s); print("n",n,"Mengen (Typen, Rang, Bits, Bits je Typ, Schlupf)",st,"Wurzelsaetze",len(saetze),"zu je",je,"b",b,"K",K,"Groesse %.2f MB"%(sum(os.path.getsize(O+"/"+f) for f in os.listdir(O))/1e6),flush=True)
if __name__=="__main__": alles(pickle.load(open(sys.argv[1],"rb")),sys.argv[2])
