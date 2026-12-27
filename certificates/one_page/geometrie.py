"""Zyklische Reihenfolgen von vier a- und vier b-Ecken, Luecken, Terme der Ungleichung und Symmetrien.
Alles ist genauso nummeriert wie in den Lean-Dateien Terms.lean, Words.lean und Lists.lean.

Muster (t,r): Wurzeln i0,i1 (a) und j0,j1 (b). t=0: zyklische Reihenfolge i0,i1,j0,j1; t=1: i0,j0,i1,j1.
  Bits von r: Kanten i0j0, i0j1, i1j0, i1j1.
Flagge z=u+32G: weitere Ecken i2 (a) und j2 (b). G=0..19 nennt die Luecken von i2 und j2 (und die Reihenfolge, falls beide in derselben Luecke liegen).
  Bits von u: Kanten i2j0, i2j1, i0j2, i1j2, i2j2."""
import itertools
import numpy as np
def cyc(x,y,z): return (x<y<z) or (y<z<x) or (z<x<y)
def srt(a,b,c,d): return cyc(a,b,c) and cyc(a,c,d)
def gap4(r,z): return 0 if cyc(r[0],z,r[1]) else 1 if cyc(r[1],z,r[2]) else 2 if cyc(r[2],z,r[3]) else 3
def gg(g,h,b): return 2*g+(0 if b else 1) if g==h else 8+3*g+(h if h<g else h-1)
def gap44(r,a,b): g=gap4(r,a); return gg(g,gap4(r,b),cyc(r[g],a,b))
def crs(x,y,u,v): return cyc(x,u,y)!=cyc(x,v,y)
cod=lambda i,j:4*i+j                      # Nummer der Kante a_i b_j
ORD4=list(itertools.permutations(range(4)))
def woerter():
    """die zehn zyklischen Reihenfolgen, 0 = a, 1 = b"""
    s=set()
    for c in itertools.combinations(range(8),4):
        w=tuple(0 if i in c else 1 for i in range(8)); s.add(min(w[i:]+w[:i] for i in range(8)))
    return sorted(s)
WORTE=woerter(); WA=[[i for i in range(8) if w[i]==0] for w in WORTE]; WB=[[i for i in range(8) if w[i]==1] for w in WORTE]
def terme(w):
    """alle Terme (t,g,h,sg) zum Wort w fuer die 576 Benennungen; sg: Kanten in der Reihenfolge u (5), v (5), r (4) und die zwei Kanten ohne Einfluss"""
    xa,xb=WA[w],WB[w]; out=[]
    for i0,i1,i2,i3 in ORD4:
        for j0,j1,j2,j3 in ORD4:
            for t in (0,1):
                r=(xa[i0],xb[j0],xa[i1],xb[j1]) if t else (xa[i0],xa[i1],xb[j0],xb[j1])
                if not srt(*r): continue
                g=gap44(r,xa[i2],xb[j2]); h=gap44(r,xa[i3],xb[j3]); u=[cod(i2,j0),cod(i2,j1),cod(i0,j2),cod(i1,j2),cod(i2,j2)]; v=[cod(i3,j0),cod(i3,j1),cod(i0,j3),cod(i1,j3),cod(i3,j3)]; R=[cod(i0,j0),cod(i0,j1),cod(i1,j0),cod(i1,j1)]
                out.append((t,g,h,u+v+R+[cod(i2,j3),cod(i3,j2)]) if g<h or (g==h and u[0]<v[0]) else (t,h,g,v+u+R+[cod(i3,j2),cod(i2,j3)]))
    return out
def paare(w):
    """Paare sich kreuzender Kanten (i0j0, i1j1) fuer alle Benennungen, jedes Paar also achtmal"""
    xa,xb=WA[w],WB[w]; return [(cod(i0,j0),cod(i1,j1)) for i0,i1,i2,i3 in ORD4 for j0,j1,j2,j3 in ORD4 if crs(xa[i0],xb[j0],xa[i1],xb[j1])]

# ---------- Symmetrien: Spiegeln des Kreises und Tauschen der beiden Seiten ----------
def bilder_wort(w):
    """(w', Kantenabbildung e->e') fuer alle Drehungen, Spiegelungen und den Tausch von a und b"""
    for sw in (0,1):
        for re in (0,1):
            for s in range(8):
                f=lambda p:((-p if re else p)+s)%8; W=[0]*8
                for p in range(8): W[f(p)]=WORTE[w][p]^sw
                if tuple(W) not in WORTE: continue
                v=WORTE.index(tuple(W)); e=[0]*16
                for i in range(4):
                    for j in range(4):
                        p,q=f(WA[w][i]),f(WB[w][j]); e[cod(i,j)]=cod(WA[v].index(q),WB[v].index(p)) if sw else cod(WA[v].index(p),WB[v].index(q))
                yield v,tuple(e)
def _geo(t,r,G,u):
    """Orte und Kanten zu Muster und Flagge; Wurzeln auf 0,100,200,300"""
    pa,pb=([0,200],[100,300]) if t else ([0,100],[200,300])
    if G<8: g=G//2; px,py=(100*g+30,100*g+60) if G%2==0 else (100*g+60,100*g+30)
    else: g,h=(G-8)//3,(G-8)%3; h+=h>=g; px,py=100*g+30,100*h+30
    E={(0,0):r&1,(0,1):r>>1&1,(1,0):r>>2&1,(1,1):r>>3&1,(2,0):u&1,(2,1):u>>1&1,(0,2):u>>2&1,(1,2):u>>3&1,(2,2):u>>4&1}; return pa+[px],pb+[py],E
def _num(pa,pb,E):
    """Umkehrung: Muster und Flagge, falls die Benennung der Wurzeln passt"""
    for t in (0,1):
        r=(pa[0],pb[0],pa[1],pb[1]) if t else (pa[0],pa[1],pb[0],pb[1])
        if srt(*r): return (t,E[0,0]|E[0,1]<<1|E[1,0]<<2|E[1,1]<<3),(E[2,0]|E[2,1]<<1|E[0,2]<<2|E[1,2]<<3|E[2,2]<<4)+32*gap44(r,pa[2],pb[2])
def muster_symmetrien():
    """dict: (P,P') -> Menge der Abbildungen z->z' der 640 Flaggen, die zu Spiegeln, Tauschen und Umbenennen der Wurzeln gehoeren"""
    out={}
    for t in (0,1):
        for r in range(16):
            D={}
            for z in range(640):
                pa,pb,E=_geo(t,r,z>>5,z&31)
                for sw in (0,1):
                    A,B=(pb,pa) if sw else (pa,pb); F={(i,j):E[j,i] if sw else E[i,j] for i in range(3) for j in range(3)}
                    for re in (0,1):
                        m=(lambda p:(-p)%400) if re else (lambda p:p)
                        for na in ((0,1,2),(1,0,2)):
                            for nb in ((0,1,2),(1,0,2)):
                                x=_num([m(A[n]) for n in na],[m(B[n]) for n in nb],{(i,j):F[na[i],nb[j]] for i in range(3) for j in range(3)})
                                if x: D.setdefault(((sw,re,na,nb),x[0]),np.zeros(640,np.int64))[z]=x[1]
            for (g,P2),p in D.items(): out.setdefault(((t,r),P2),set()).add(tuple(p))
    return out
if __name__=="__main__":
    S=muster_symmetrien(); rest=[(t,r) for t in (0,1) for r in range(16)]; bahnen=[]
    while rest: P=rest[0]; B={Q for (A,Q) in S if A==P}; bahnen.append(sorted(B)); rest=[x for x in rest if x not in B]
    print("Terme je Wort",[len(terme(w)) for w in range(10)]); print(len(bahnen),"Bahnen von Mustern:",bahnen); print("Stabilisatoren",[len(S[b[0],b[0]]) for b in bahnen]); print("Woerter bis auf Symmetrie",sorted({min(v for v,_ in bilder_wort(w)) for w in range(10)}))
