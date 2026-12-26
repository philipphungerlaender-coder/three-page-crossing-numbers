import random
def cr(posA,posB,P):
    m,n=len(posA),len(posB); c=0
    for s in range(m):
        for t in range(s+1,m):
            for v in range(n):
                for w in range(n):
                    if v==w or P[s][v]!=P[t][w]: continue
                    x,y=sorted((posA[s],posB[v])); u,z=posA[t],posB[w]
                    if (x<u<y)!=(x<z<y): c+=1
    return c
def normal(a,b):
    A=[];B=[];pos=0;cA=[];cB=[]
    for i in range(3):
        for _ in range(a): A.append(pos); cA.append(i); pos+=1
        for _ in range(b): B.append(pos); cB.append(i); pos+=1
    P=[[(cA[s]+cB[v])%3 for v in range(3*b)] for s in range(3*a)]
    return A,B,P,cA,cB
rnd=random.Random(1)
if __name__=="__main__":
  for a,b in ((2,2),(3,3),(3,4),(4,3)):
      A,B,P,cA,cB=normal(a,b); U=9*a*(a-1)*b*(b-1)//4; assert cr(A,B,P)==U
      x=a-1 # letzter Knoten von A_0
      ok=True
      for _ in range(40):
          Q=[r[:] for r in P]
          for v in range(3*b):
              if cB[v]==0: Q[x][v]=rnd.randrange(3)
          ok&=cr(A,B,Q)==U
      print(a,b,U,ok)
  