"""Prueft die Formel (star) des Papers an Zufallsfaellen nach Definition: ein Knoten x aus A_0 gegen die Normalzeichnung (Reihenfolge A0 B0 A1 B1 A2 B2, Seite i + j),
bei r = 0 um k Plaetze nach rechts in B_0 geschoben, beliebige Seiten an x. h und r sind die Zahlen der Knoten von A_0 vor und nach x. Aufruf: python3 pruefe_stern.py"""
import random
rnd=random.Random(5); mind=10**9; n0=0; N=0
for it in range(3000):
    a,b=rnd.randint(1,5),rnd.randint(1,5); h=rnd.randint(0,a-1); r=a-1-h; k=rnd.randint(0,b) if r==0 else 0
    # Kreis: h Knoten von A_0, [x], r Knoten von A_0, B_0, A_1, B_1, A_2, B_2
    seq=[('a',0)]*h+[('x',0)]+[('a',0)]*r+[('b',0)]*b
    if k: seq=[('a',0)]*h+[('b',0)]*k+[('x',0)]+[('b',0)]*(b-k)
    seq+=[('a',1)]*a+[('b',1)]*b+[('a',2)]*a+[('b',2)]*b
    px=[i for i,(c,_) in enumerate(seq) if c=='x'][0]; Bv=[(i,j) for i,(c,j) in enumerate(seq) if c=='b']; Av=[(i,j) for i,(c,j) in enumerate(seq) if c=='a']
    q=rnd.random(); pg={}
    for i,j in Bv: pg[i]=j if rnd.random()<q else rnd.randrange(3)
    c=0
    for y,j in Bv:
        lo,hi=min(px,y),max(px,y)
        for x2,i2 in Av:
            for y2,j2 in Bv:
                if y2!=y and (i2+j2)%3==pg[y] and ((lo<x2<hi)!=(lo<y2<hi)): c+=1
    s=sum(1 for y,j in Bv if j==0 and y>px and pg[y]!=0); t=sum(1 for y,j in Bv if j==1 and pg[y]==0); t2=sum(1 for y,j in Bv if j==1 and pg[y]==2); w=sum(1 for y,j in Bv if j==2 and pg[y]!=2); u=b-k
    R=3*(a-1)*b*(b-1)+2*(a-1)*u*k+2*r*(s*s+t*t)+4*h*u*t+4*r*u*t2+2*h*(t2-k)**2+2*h*(w-k)**2
    assert 2*c>=R,(a,b,h,r,k,2*c,R); mind=min(mind,2*c-R); n0+=(2*c==R); N+=1
print(N,'Faelle, kleinster Abstand',mind,', Gleichheit in',n0)
