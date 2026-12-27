"""Erzeugt Numbers.lean (Saetze ueber die Kreuzungszahlen) und Challenge_Zusatz.lean (nur die Aussagen).  Aufruf: python3 aussagen.py "4:9/625,5:21/2500,6:27/5000" Numbers.lean Challenge_Zusatz.lean"""
import sys
from math import gcd
W={4:'four',5:'five',6:'six',7:'seven',8:'eight',9:'nine',10:'ten'}
def satz(k,p,q):
    # 4p m^2n^2 + q mn <= 4q c + q mn(m+n), gekuerzt
    g=gcd(4*p,q); a,b,c=4*p//g,q//g,4*q//g; dez=f"{p/q:.5f}".rstrip('0')
    kopf=f"""/-- The {k}-page crossing number `c` of `K_{{m,n}}` satisfies `{dez} m² n² - m n (m + n) / 4 + m n / 4 ≤ c ≤ m (m - 1) n (n - 1) / {4*k*k}`. -/
theorem crossing_number_{W[k]}_pages (m n c : Nat) (h : IsBookCrossingNumber m n {k} c) :
    {a} * (m * m * (n * n)) + {b} * (m * n) ≤ {c} * c + {b} * (m * n * (m + n)) ∧ {4*k*k} * c ≤ m * (m - 1) * (n * (n - 1)) :="""
    beweis=f""" by
  obtain ⟨⟨D, hD⟩, hc⟩ := h
  have h1 := OnePage.{W[k]}_pages D
  have h2 := OnePage.upper_bound m n {k} (by decide)
  have h3 := Nat.mul_le_mul_left (4 * ({k} * {k})) (hc (OnePage.classDrawing m n {k} (by decide)))
  rw [hD] at h1
  generalize m * (m - 1) * (n * (n - 1)) = U at *
  generalize m * m * (n * n) = A at *
  generalize m * n * (m + n) = B at *
  generalize m * n = E at *
  constructor <;> omega
"""
    return kopf,beweis
if __name__=="__main__":
    L=[]
    for t in sys.argv[1].split(','): k,x=t.split(':'); p,q=x.split('/'); L.append((int(k),int(p),int(q)))
    ex="""/-- The crossing numbers in these statements exist. -/
theorem exists_crossing_number_pages (m n k : Nat) (hk : 0 < k) : ∃ c, IsBookCrossingNumber m n k c :="""
    allg="""/-- For every number `k` of pages the crossing number is at most `(1 / k²) (m choose 2) (n choose 2)` (de Klerk, Pasechnik and Salazar). -/
theorem crossing_number_pages_upper (m n k c : Nat) (hk : 0 < k) (h : IsBookCrossingNumber m n k c) : 4 * (k * k) * c ≤ m * (m - 1) * (n * (n - 1)) :="""
    allgb=""" by
  exact Nat.le_trans (Nat.mul_le_mul_left _ (h.2 (OnePage.classDrawing m n k hk))) (OnePage.upper_bound m n k hk)
"""
    open(sys.argv[2],'w').write("import BookCrossing.OnePage.Upper\n"+"".join(f"import BookCrossing.OnePage.Pages{k}\n" for k,_,_ in L)+"/-! # Crossing numbers of `K_{m,n}` on four and more pages: the statements for the paper -/\nnamespace BookCrossing\n\n"+allg+allgb+"\n"+"\n".join(a+b for a,b in (satz(*x) for x in L))+"\n"+ex+"\n  OnePage.exists_crossing_number m n k hk\nend BookCrossing\n")
    open(sys.argv[3],'w').write("\n\n".join([allg+" sorry"]+[satz(*x)[0]+" sorry" for x in L]+[ex+" sorry"])+"\n")
