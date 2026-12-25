# Certificates of the formal proof

These programs were used to find the integer functions in the Lean files `BookCrossing/K5/Data1.lean`, `K5/Data2*.lean`, `K6/Data.lean`, `K7/Data1.lean`, `K7/Data2*.lean` and `Flag/Data.lean`. They are not needed for checking anything: the Lean kernel verifies the data without any assumption about their origin. The programs are research code with German comments. Run them in an empty working directory; every program writes its result there. NumPy, SciPy, python-flint and mpmath are needed.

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

Case 1 (no type from the orbit of 2|2001112), about 10 minutes:

    basis_bauen.py                                       # symmetry-adapted basis (file basis7.pkl, 175 MB)
    eins_schnell.py 1.613 400 1 0.001 f1.npz 2:2001112   # numerical solution of low rank
    fall1_fn7.py f1.npz 10 30 Data1.lean                 # rounding, exact check, Lean file

Case 2 (list contains the type 2|2001112), about one hour. It needs three small C++ libraries and a processor with AVX-512. In the directory `m7`:

    g++ -O3 -march=native -fopenmp -shared -fPIC zeile.cpp -o zeile.so
    g++ -O3 -march=native -fopenmp -shared -fPIC nls2.cpp -o libnls2.so
    g++ -O3 -march=native -fopenmp -shared -fPIC exakt_pruef.cpp -o libpruef.so

`TAB` is the list of the least distances that are required for the different kinds of pairs:

    export TAB=0.002,0.001,0.001,0.001,0.0005,0.0001,0.0002,0.0002,0.0002,0.0002

    lauf2.py 100000 700 0.3 0.0 50 start.npz                                                     # splitting method, 700 seconds
    INN=6 CG=150 nlsa.py start.npz a1.npz $TAB 0.05 3 5                                          # Newton method for P of low rank
    INN=6 CG=150 nlsa.py a1.npz a2.npz $TAB 0.02 10 5
    UB=16 INN=6 CG=200 nlsa.py a2.npz a3.npz $TAB 0.02 10 5
    DELTA=1e-4 UB=16 INN=6 CG=300 nlsa.py a3.npz a4.npz $TAB 0.02 7 5
    exakt_g.py a4.npz g.pkl 16                                                                   # exact values of P at the pairs with equality
    RANG=110 DELTA=1e-3 INN=6 CG=200 nlsb.py g.pkl a4.npz b110.npz $TAB 0.02 8 5                 # these values fixed, smaller and smaller rank
    RANG=80 DELTA=1e-3 INN=6 CG=200 nlsb.py g.pkl b110.npz b80.npz $TAB 0.03 10 5
    RANG=60 DELTA=1e-3 INN=6 CG=200 nlsb.py g.pkl b80.npz b60.npz $TAB 0.03 12 5
    RANG=50 DELTA=1e-3 INN=6 CG=200 nlsb.py g.pkl b60.npz b50.npz $TAB 0.03 12 5
    exakt_w.py g.pkl b50.npz w.pkl 2 2                                                           # integer functions for the fixed part
    DELTA=1e-3 INN=6 CG=200 nlsc.py g.pkl w.pkl w.pkl.npz c.npz $TAB 0.03 15 5                   # adapts the remaining part
    runde_r.py g.pkl w.pkl c.npz x.pkl 123                                                       # rounding, exact check of all pairs
    mkdir out; fall2_lean7.py x.pkl out 20                                                       # Lean files in the directory out

After every call of `nlsa.py`, `nlsb.py` and `nlsc.py` the last line of the output should show no negative pairs (`neg 0`), at least from `a4.npz` on. The output of `runde_r.py` has to contain `negativ 0`. If it does not, take a smaller last argument, that is, a finer grid. These steps give 115 functions. The certificate in `BookCrossing/K7` was found in the same way, but with `RANG=42` in the call of `nlsc.py` and the grid 983, which gives 107 functions with smaller values. With this rank the Newton method does not always converge.

`pruefe_k7.py` is independent of these programs. It reads `BookCrossing/K7/Data1.lean` and `Data2*.lean`, recomputes the numbers of crossings from the positions of the vertices and tests both inequalities for all pairs of types in exact integers (about one minute, only NumPy).

## All m and n (directory `mn`)

    loeser.py 3 3 3 600 "[(3,1,0,1),(1,1,1,1)]" sdp.npz    # semidefinite program of the flag algebra for 3 + 3 vertices
    runden_mn.py sdp.npz 15 zert.npz                        # integer functions (15 bits), exact check of all cases
    lean_mn.py zert.npz Data.lean                           # Lean file

`pruefe_mn.py` is independent of these programs. It reads `BookCrossing/Flag/Data.lean`, recomputes all cases of the inequality from the definitions in exact integers and prints the resulting bound (about one second, only NumPy).
