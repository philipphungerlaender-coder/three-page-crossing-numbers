"""Reihenfolge der Schritte, mit denen die Ziffern eines Produktblocks auf die Kanten verteilt werden: kuerzester Weg fuer ein einfaches Kostenmodell des Lean-Kerns."""
import heapq,itertools,sys,random
from functools import lru_cache
COP=12.0     # Mikrosekunden je Schritt
CBY=1/3000.  # Mikrosekunden je Byte
def gr(top): return 6*3**(top+1) if top>=0 else 6
@lru_cache(None)
def best(es,D,nmax=9):
    """es[k]: Ziel der Variablen an Stelle k (Kante; >=D fest). Rueckgabe (Kosten, Plan). Zustand: ort je Variable (Stelle, oder -1 fertig fest, oder 100+e fertig frei)"""
    n=len(es); start=tuple(range(n)); Q=[(0,0,start,())]; seen={}; z=0
    ziel=lambda st: all(s==-1 or s>=100 for s in st)
    while Q:
        c,_,st,pl=heapq.heappop(Q)
        if st in seen: continue
        seen[st]=1
        if ziel(st): return c,pl
        occ=[s if s<100 else s-100 for s in st if s!=-1]; top=max(occ); g=gr(top)
        for k in range(n):
            s=st[k]
            if s==-1 or s>=100: continue
            rest=[o for o in occ if o!=s]; r=max(rest) if rest else -1
            if es[k]>=D:
                # land (bis g), shift (bis g nach rechts): im Mittel 2/3 g und g/3..
                nc=c+2*COP+CBY*(0.67*g+gr(max(r,0))*0.67); ns=st[:k]+(-1,)+st[k+1:]
                if ns not in seen: z+=1; heapq.heappush(Q,(nc,z,ns,pl+(('f',s,es[k]),)))
            else:
                e=es[k]
                if e not in rest:
                    nt=max(r,e); nc=c+10*COP+CBY*(3*0.67*g+3*0.5*gr(max(r,0))+0.33*gr(nt)+1.0*gr(nt)*1.5); ns=st[:k]+(100+e,)+st[k+1:]
                    if ns not in seen: z+=1; heapq.heappush(Q,(nc,z,ns,pl+(('f',s,e),)))
                elif True:
                    # Zwischenplatz: niedrigste freie Stelle
                    t=min(j for j in range(20) if j not in rest and j!=s)
                    if t<nmax:
                        nt=max(r,t); nc=c+10*COP+CBY*(3*0.67*g+3*0.5*gr(max(r,0))+0.33*gr(nt)+1.0*gr(nt)*1.5); ns=st[:k]+(t,)+st[k+1:]
                        if ns not in seen: z+=1; heapq.heappush(Q,(nc,z,ns,pl+(('m',s,t),)))
    return None
D=8
def schritte(es):
    """Plan mit Masken: ('f',i,e,M) bzw. Zwischenplatz ('m',i,t,M)"""
    c,pl=best(tuple(min(x,D) for x in es),D); occ=set(range(len(es))); out=[]; ort=list(range(len(es)))
    for a,s,e in pl:
        k=ort.index(s); occ.discard(s); M=sorted(occ,reverse=True)
        if a=='f':
            z=es[k]; out.append(('f',s,z,M)); ort[k]=None
            if z<D: occ.add(z)
        else: out.append(('m',s,e,M)); occ.add(e); ort[k]=e
    return out
def lean(S): return "["+", ".join(f".{s[0]} {s[1]} {s[2]} [{', '.join(map(str,s[3]))}]" for s in S)+"]"
