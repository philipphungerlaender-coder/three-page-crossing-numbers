#!/usr/bin/env python3
"""Checks a one-page certificate without Lean. The numbers are read from the Lean file (OnePage/Data<k>.lean).

For every cyclic order of four a-vertices and four b-vertices and every set g of edges between them (10 * 2^16 cases) it computes, in integers,
    A * X(g) + D - sum of the weights of the edges in g - E * Y(g) - S(g),
where X(g) is eight times the number of crossings of g, Y(g) is 24 times the number of pairs of edges of g with a common vertex and S(g) is the sum of the products over all 576 ways
to name the vertices, and checks that no value is negative. It then checks that the weights of the sixteen edges have the sum >= 576 B + k D.
This gives the constant (k B + 2 E) / (2 k A) for all m and n, and the smaller error term for m, n >= A / (2 E).

The geometry is written from scratch here, this file does not use the programs that produced the certificate.
Usage: python3 pruefe_eine_seite.py Data4.lean [Data5.lean ...]"""
import re,sys,itertools
import numpy as np

# positions of the a-vertices on a circle with the positions 0, ..., 7, in the order of the Lean files
ORDERS=[(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,2,6),(0,1,3,4),(0,1,3,5),(0,1,3,6),(0,1,4,5),(0,1,4,6),(0,2,4,6)]
turned={tuple(sorted((x+s)%8 for x in o)) for o in ORDERS for s in range(8)}
assert len(turned)==70   # every set of four positions is a rotation of one of the ten sets

def read(path):
    s=open(path).read(); k=int(re.search(r"Certificate for (\d+) pages",s).group(1)); rows={}
    for name,body in re.findall(r"def (\w+) : List Nat := \[(.*?)\]",s,re.S):
        t,r=re.fullmatch(r"\w+?_([ab])_(\d+)",name).groups(); rows["ab".index(t),int(r)]=[int(x,16) for x in re.sub(r"\s","",body).split(",") if x]
    assert len(rows)==32
    A,B,E=(int(re.search(rf"\n  {c} := (\d+)",s).group(1)) for c in "ABE"); tail=s[s.index("\n  dd :="):]
    dd=[int(x) for x in re.search(r"dd := \[([\d, ]+)\]",tail).group(1).split(",")]
    lists=lambda t:[[int(x) for x in y.split(",")] for y in re.findall(r"\[([\d, ]+)\]",t)]
    wp=lists(tail[tail.index("wp :="):tail.index("wn :=")]); wn=lists(tail[tail.index("wn :="):]); assert len(dd)==len(wp)==len(wn)==10 and all(len(x)==16 for x in wp+wn)
    for t in "ab":  # the tree in the file lists the tables in the order of their numbers
        body=re.search(rf"def \w+_{t} : T \(List Nat\) 4 :=\n(.*?)\n(?=def)",s,re.S).group(1); assert [int(x) for x in re.findall(rf"_{t}_(\d+)",body)]==list(range(16))
    return k,A,B,E,dd,np.array(wp)-np.array(wn),rows

def products(rows):
    """Q[t][r][x][y] = sum over all rows of (entry x) * (entry y)"""
    Q=np.zeros((2,16,640,640),np.int64)
    for (t,r),numbers in rows.items():
        assert len(numbers)<=85
        for N in numbers:
            assert N>>(48*640)==0
            v=np.frombuffer(N.to_bytes(48*640//8,"little"),dtype="<u2").reshape(640,3).T.astype(np.int64)-32768; Q[t,r]+=v.T@v
    return Q

def check(path):
    k,A,B,E,dd,weights,rows=read(path); Q=products(rows); g=np.arange(1<<16); good=True
    for order,D,w in zip(ORDERS,dd,weights):
        a=list(order); b=[x for x in range(8) if x not in order]; e=[[(g>>(4*i+j))&1 for j in range(4)] for i in range(4)]
        inside=lambda p,q,x:min(p,q)<x<max(p,q)
        Y=24*(sum(e[i][j]*e[i][j2] for i in range(4) for j,j2 in itertools.combinations(range(4),2))+sum(e[i][j]*e[i2][j] for j in range(4) for i,i2 in itertools.combinations(range(4),2)))
        X=np.zeros(1<<16,np.int64); S=np.zeros(1<<16,np.int64)
        for i,i2 in itertools.combinations(range(4),2):
            for j,j2 in itertools.permutations(range(4),2):
                if inside(a[i],b[j],a[i2])!=inside(a[i],b[j],b[j2]): X+=8*e[i][j]*e[i2][j2]
        for i0,i1 in itertools.permutations(range(4),2):
            for j0,j1 in itertools.permutations(range(4),2):
                dist=lambda p:(p-a[i0])%8                      # clockwise distance from the first root
                i_1,j_0,j_1=dist(a[i1]),dist(b[j0]),dist(b[j1])
                if i_1<j_0<j_1: t=0
                elif j_0<i_1<j_1: t=1
                else: continue
                roots=[0,i_1,j_0,j_1]; r=e[i0][j0]+2*e[i0][j1]+4*e[i1][j0]+8*e[i1][j1]
                def flag(i,j):
                    x,y=dist(a[i]),dist(b[j]); p=sum(z<x for z in roots)-1; q=sum(z<y for z in roots)-1   # arcs that contain the two vertices
                    arc=2*p+(x>y) if p==q else 8+3*p+q-(q>p)
                    return 32*arc+e[i][j0]+2*e[i][j1]+4*e[i0][j]+8*e[i1][j]+16*e[i][j]
                for i2,i3 in itertools.permutations([x for x in range(4) if x not in (i0,i1)]):
                    for j2,j3 in itertools.permutations([x for x in range(4) if x not in (j0,j1)]): S+=Q[t][r,flag(i2,j2),flag(i3,j3)]
        value=A*X+D-sum(int(w[4*i+j])*e[i][j] for i in range(4) for j in range(4))-E*Y-S; rest=int(w.sum())-576*B-k*D
        good&=bool(value.min()>=0) and rest>=0
        print("  order "+"".join("a" if x in order else "b" for x in range(8))+f": smallest value {value.min()}, sum of the weights - (576 B + k D) = {rest}",flush=True)
    c=(k*B+2*E)/(2*k*A); print(f"{path}: {k} pages, constant {c:.8f} = {400*k*k*c:.2f} percent of 1/(4k^2), smaller error term for m, n >= {-(-A//(2*E)) if E else 'infinity'}, "+("OK" if good else "NOT OK"),flush=True)
    return good

if __name__=="__main__": sys.exit(0 if all([check(p) for p in sys.argv[1:]]) else 1)
