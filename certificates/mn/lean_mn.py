"""Schreibt die Datei BookCrossing/Flag/Data.lean. Aufruf: Zertifikat Ausgabe"""
import numpy as np, sys
z=np.load(sys.argv[1]); A,B=int(z['A']),int(z['B']); o=2**14
def num(v): return sum((int(x)+o)<<(16*i) for i,x in enumerate(v))
aus=["/-! Certificate for the general lower bound: integer functions on the flags with roots `a a a b` (five colour patterns) and `a b`.",
"Every number packs 27 values `u + 2 ^ 14` (16 bits each), one for every triple of pages. -/","namespace BookCrossing.Flag",""]
aus.append(f"def cA : Nat := {A}\ndef cB : Nat := {B}\n")
for t in range(5):
    U=z[f'U1_{t}']; assert abs(U).max()<o
    aus.append(f"def tab1_{t} : List (List Nat) := [\n"+",\n".join("  ["+", ".join(hex(num(U[27*g:27*g+27,r])) for g in range(4))+"]" for r in range(U.shape[1]))+"]\n")
U=z['U3']; aus.append("def tab3 : List (List Nat) := [\n"+",\n".join("  ["+", ".join(hex(num(U[27*g:27*g+27,r])) for g in range(6))+"]" for r in range(U.shape[1]))+"]\n")
aus.append("end BookCrossing.Flag"); open(sys.argv[2],'w').write("\n".join(aus)+"\n")
