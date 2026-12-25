# Certificates of the formal proof

These programs were used to find the integer functions in the Lean files `BookCrossing/K5/Data1.lean`, `K5/Data2*.lean`, `K6/Data.lean`, `K7/Data.lean` and `Flag/Data.lean`. They are not needed for checking anything: the Lean kernel verifies the data without any assumption about their origin. The programs are research code with German comments. Run them in an empty working directory; every program writes its result there. NumPy, SciPy, python-flint and mpmath are needed.

The numerical solutions come from an ADMM iteration with a time limit in seconds, so a new run gives slightly different functions, and the parameters below are typical values. The rounding steps are deterministic.

## m = 5 (directory `m5`)

Case 1 (no type from the orbit of 0|00112):

    fall1_eins.py 0.622807 600 0.02 0.002 f1a.npz    # numerical solution of low rank
    fall1_daten.py                                   # functions on the one-page types
    fall1_fn.py 10 36 Data1.lean                     # rounding, exact check, Lean file

Case 2 (list contains the type 0|00112):

    zentrum.py 600 0 0 z.npz none.npz                # interior solution, multiplier u
    ugitter2.py z.npz 64 u64.json                    # u on the 13 types of the known solutions, denominator 64
    gwahl.py z.npz u64.json 64 g64.json              # exact Gram matrix on these types
    gfest.py g64.json 600 0 0.00002 q.npz z.npz un64.json   # solution with fixed Gram matrix
    exakt2.py q.npz 9 17 20 1e-3                     # exact rounding, writes fall2.pkl
    fall2_fn.py . 100                                # exact check, Lean files

The files `u64.json`, `un64.json` (u on 21 further types with sharp inequalities) and `g64.json` in `m5` are the ones used for the final certificate.

## m = 6 (directory `m6`)

`eins6.py`, `gramtest3.py`, `gnett.py`, `exakt6a.py`, `exakt6b.py`, `gramtest4.py`, `exakt6c.py` to `exakt6f.py`, `fall6_fn.py K6.lean`, in this order. The bound is attained, so the values on the types of the optimal solutions are fixed by an exact linear system.

## m = 7 (directory `m7`)

    eins7.py 1.58 1500 0.0001 s158.npz               # first solution
    rang7.py 1.58 3000 0.3 r158.npz 0.0005           # solution of low rank
    fall7_fn.py r158.npz 13 36 Data.lean             # rounding, check, Lean file

## All m and n (directory `mn`)

    loeser.py 3 3 3 600 "[(3,1,0,1),(1,1,1,1)]" sdp.npz    # semidefinite program of the flag algebra for 3 + 3 vertices
    runden_mn.py sdp.npz 15 zert.npz                        # integer functions (15 bits), exact check of all cases
    lean_mn.py zert.npz Data.lean                           # Lean file

`pruefe_mn.py` is independent of these programs. It reads `BookCrossing/Flag/Data.lean`, recomputes all cases of the inequality from the definitions in exact integers and prints the resulting bound (about one second, only NumPy).
