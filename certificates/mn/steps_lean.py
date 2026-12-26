"""Schreibt BookCrossing/Flag/Steps.lean: Nummern der Kanten und die Ablaufplaene. Aufruf: zielordner"""
import sys; from plaene import *
NUM=[8, 9, 5, 0, 3, 2, 10, 6, 4, 7, 1, 11]
ed=lambda i,j:NUM[4*i+j]
def nest(f,dims,kopf=()):
    """geschachtelte Liste; f(index) -> str oder None (leer)"""
    if len(kopf)==len(dims): return f(kopf) or "[]"
    return "["+(",\n" if len(kopf)<len(dims)-1 else ", ").join(nest(f,dims,kopf+(k,)) for k in range(dims[len(kopf)]))+"]"
def s1(k):
    i0,i1,j2,j3=k
    if i0==i1 or j2>=j3: return None
    i2=3-i0-i1; e=[ed(i,j) for j in (j2,j3) for i in (i0,i1,i2)]; return lean(schritte(e[::-1]))
def s2(k):
    i0,j0,j1,j2=k
    if len({j0,j1,j2})<3: return None
    j3=6-j0-j1-j2; i1,i2=[i for i in range(3) if i!=i0]; e=[ed(i,j) for i in (i1,i2) for j in (j0,j1,j2,j3)]; return lean(schritte(e[::-1]))
def s3(k):
    i0,j0,j1,j2=k
    if len({j0,j1,j2})<3: return None
    j3=6-j0-j1-j2; i1,i2=[i for i in range(3) if i!=i0]; e=[ed(i1,j0),ed(i1,j1),ed(i0,j2),ed(i1,j2),ed(i2,j0),ed(i2,j1),ed(i0,j3),ed(i2,j3)]; return lean(schritte(e[::-1]))
if __name__=="__main__":
    o=["import BookCrossing.Flag.Sched","/-! Numbers of the edges and lists of steps for the rearrangements, found by a search for short computations. Every list is checked in `Word.lean`. -/","namespace BookCrossing.Flag",
       "/-- number of the edge between the vertices `i` of the first part and `j` of the second part, at place `4 * i + j`; the edges 8 to 11 have fixed pages -/",
       f"def edL : List Nat := {NUM}",
       "/-- steps for `t1`; indices `i0, i1, j2, j3` -/","def sch1 : List (List (List (List (List Step)))) := "+nest(s1,(3,3,4,4)),
       "/-- steps for `t2`; indices `i0, j0, j1, j2` -/","def sch2 : List (List (List (List (List Step)))) := "+nest(s2,(3,4,4,4)),
       "/-- steps for `t3`; indices `i0, j0, j1, j2` -/","def sch3 : List (List (List (List (List Step)))) := "+nest(s3,(3,4,4,4)),"end BookCrossing.Flag"]
    s="\n".join(o)+"\n"; open(sys.argv[1]+"/Steps.lean","w").write(s); print("Steps.lean",len(s),"Zeichen")
