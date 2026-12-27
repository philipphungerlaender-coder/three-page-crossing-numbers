"""Writes the Lean file in which the kernel checks the certificate.  Call: python3 vorlage.py k p q N0 Pages.lean   (constant p/q, smaller error term for m, n >= N0)"""
import sys
W={4:'four',5:'five',6:'six',7:'seven',8:'eight',9:'nine',10:'ten',11:'eleven',12:'twelve'}
k,p,q,N=map(int,sys.argv[1:5]); a,b=4*p,q
s=f"""import BookCrossing.OnePage.Main
import BookCrossing.OnePage.Data{k}
/-! The lower bounds for {W[k]} pages. The kernel checks the certificate for each of the ten cyclic orders. -/
set_option Elab.async false
namespace BookCrossing.OnePage
open BookCrossing
theorem c{k}_short : shortC C{k} = true := by decide +kernel
theorem c{k}_small : (ten.all fun w => okB C{k} w && okK C{k} {k} w) = true := by decide +kernel
"""+"".join(f"theorem c{k}_{w} : okW C{k} {w} = true := by decide +kernel\n" for w in range(10))+f"""theorem c{k}_ok : certOK C{k} {k} := certOK_of C{k} {k} c{k}_short (fun w hw => by have h := List.all_eq_true.1 c{k}_small w hw; rwa [Bool.and_eq_true] at h) {' '.join(f'c{k}_{w}' for w in range(10))}
/-- Every {W[k]}-page drawing of `K_{{m,n}}` has at least `({p} / {q}) m² n² - m n (m + n - 1) / 4` crossings. -/
theorem {W[k]}_pages {{m n : Nat}} (D : BookDrawing m n {k}) : {a} * (m * m * (n * n)) + {b} * (m * n) ≤ {b} * (4 * crossings D + m * n * (m + n)) :=
  lower_bound_const C{k} c{k}_ok {p} {q} (by decide) (by decide) D
/-- For `m, n ≥ {N}` every {W[k]}-page drawing of `K_{{m,n}}` has at least `({p} / {q}) m² n² - m n (m + n - {k}) / {4*k}` crossings. -/
theorem {W[k]}_pages_large {{m n : Nat}} (hm : {N} ≤ m) (hn : {N} ≤ n) (D : BookDrawing m n {k}) :
    4 * {k} * {p} * (m * m * (n * n)) + {k} * {q} * (m * n) ≤ {q} * (4 * {k} * crossings D + m * n * (m + n)) :=
  lower_bound_large_const C{k} c{k}_ok {p} {q} {N} (by decide) (by decide) (by decide) hm hn D
end BookCrossing.OnePage
"""
open(sys.argv[5],'w').write(s)
