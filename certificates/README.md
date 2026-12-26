# Certificates of the formal proof

These programs were used to find the integer functions in the Lean files `BookCrossing/K5/Data1.lean`, `K5/Data2*.lean`, `K7/Data1.lean`, `K7/Data2*.lean`, `K8/Data.lean`, `K9/Data.lean`, `K9/Exact/` and `Flag/Data.lean`, and the lists in `K6/Exact/`. They are not needed for checking anything: the Lean kernel verifies the data without any assumption about their origin. The programs are research code with German comments. Run them in an empty working directory; every program writes its result there. NumPy, SciPy, python-flint, mpmath and, for m = 9, Clarabel are needed.

A new run gives slightly different functions, and the parameters below are typical values. The rounding steps are deterministic.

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

## m = 6 (directory `k6_exact`)

`generate.py` runs both searches outside of Lean and writes the list of 339 multisets and the ranges into which the searches are divided. See [`k6_exact/README.md`](k6_exact/README.md).

## m = 9 (directory `m9`)

The programs work for every m divisible by 3 and use functions that are given relative to the gap of a vertex. Two small C++ libraries are needed:

    g++ -O3 -march=native -fopenmp -shared -fPIC sep.cpp -o sep.so
    g++ -O3 -march=native -shared -fPIC hess.cpp -o hess.so

`rel.py` contains the types, the costs, the symmetries and the spaces of functions, `ipm.py` the interior point method. The bounds are attained, so the values of the sum of squares at many pairs of types are fixed. They are determined first (`exakt.py`, `exakt_ad.py`, `gram9.py`, `gram_vor.py`), then rounded exactly (`exq.py`), and only the rest is rounded with some slack. The steps are

- `bordad.py`: numerical solution with the linear terms and the inequality for the diagonal. Pairs of types and functions are added step by step, and the constant error is minimized. This takes a few hours for m = 9.
- `qx.py`: exact part
- `restb.py`: rest, with some slack
- `rundeb.py`: rounding, exact check of all pairs, lists of the types close to the optimal types I and II
- `lean_exakt.py`: Lean file `K9/Data.lean`
- `kurz/kurz.py`: the shorter lists, the three small quadratic forms and the parts of the search for each of the two lists, Lean files in `K9/Exact` (about two minutes)

For m = 9 the final steps were (`a.npz` is a solution from `bordad.py`, `gram9.txt` contains the values of the sum of squares at the pairs of optimal types):

    GRAM="$(cat gram9.txt)" S2=0.0166 python3 qx.py a.npz q.npz 240
    AL=3 E0=3/2 O0=1/2 N1=1 S1=0.0002 DELTA=0.0008 DD=0.004 python3 restb.py q.npz a.npz r.npz 40 6000 6
    AL=3 E0=3/2 O0=1/2 N1=1 S1=1/5000 python3 rundeb.py q.npz r.npz z.pkl 3600 0.0166
    python3 lean_exakt.py z.pkl Data.lean K9 C9
    cd kurz && g++ -O2 -o gewicht gewicht.cpp && python3 kurz.py ../../../BookCrossing/K9

The other calls and parameters are described at the top of each file. `pruefe_exakt.py` is independent of these programs. It reads `BookCrossing/K9/Data.lean`, recomputes the numbers of crossings from the positions of the vertices and tests all inequalities in exact integers (less than a minute, only NumPy). It also recomputes the number 1443 in the theorem. `pruefe_kurz.py` does the same for the two short lists and the files in `K9/Exact`, and repeats the search with another method (a few seconds).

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

## m = 8 (directory `m8`)

The value 7/3 of q_8 is attained by many solutions with three types, so equality is forced at many pairs of types. The certificate consists of weights for the pairs of types, which use the optimality conditions of first and second order, and a sum of squares. The programs for the numerical solution are in `m8/numerik`, the ones for the exact certificate and the Lean file in `m8/exakt`. The steps are described in [`m8/README.md`](m8/README.md).

`m8/pruefe_k8.py` is independent of these programs. It reads `BookCrossing/K8/Data.lean`, recomputes the numbers of crossings from the positions of the vertices and tests the inequality for all 57,421,872 pairs of types in exact integers. It also checks the twelve optimal types and the short list of 249 types in `BookCrossing/K8/Short.lean` (about 15 seconds, only NumPy). `m8/genau/pruefe_genau.py` checks all finite computations for the exact value for large n: the short list, the 145 types that remain, the three products, the 27 quadratic forms and the searches (about 10 seconds, only NumPy).

## m = 4, 7, 10, 13, … (directory `one`)

The better drawings for these m do not need a certificate. `pruefe_familie.py` counts their crossings from the definition for m ≤ 19 and n ≤ 30, checks the weights for n → ∞, and counts the crossings of the drawings for m = 8 and n ≤ 30.

## All m and n (directory `mn`)

About two and a half hours in total on two processor cores, with up to 8 GB of memory. In the directory `mn`:

    g++ -O3 -march=native -fopenmp -shared -fPIC sp.cpp -o sp.so
    g++ -O3 -march=native -fopenmp pruefe_schnell.cpp -o pruefe_schnell

    bau.py                                                        # drawings of K_{3,4} up to symmetry and the matrices of the semidefinite program
    objekt.py                                                     # flags of the drawings of de Klerk, Pasechnik and Salazar in the limit
    SKAL=0.004 nlp.py 0.109 3e-4 50 16,40,100 a.npz               # Newton method for matrices of low rank, from a random start
    DELTA=0.05 SIG=0 nlp.py 0.109 3e-4 3000 16,40,100 b.npz a.npz
    DELTA=0.05 SIG=0 nlp.py 0.110 2e-4 3000 16,40,100 c.npz b.npz # until no inequality is violated (`neg 0`)
    GA=1/600 GB=1/600 DELTA=0.01 SIG=1e-3 HALT=2e-6 nlp3.py 0.110 2e-4 25 16,40,100 d.npz c.npz
                                                                  # with the terms for two edges on the same page with a common vertex
    runden_mn.py d.npz 11/100 100000000 1/600 tabellen.txt        # rounding to integers, A = 10^8, B = 5166666, E = 500001
    ./pruefe_schnell tabellen.txt 100000000 5166666 500001 500001 # exact check of all cases
    lean_mn.py tabellen.txt 100000000 5166666 500001 500001 ../../BookCrossing/Flag     # Data.lean
    tab_lean.py ../../BookCrossing/Flag                           # files with the names of the tables of products
    steps_lean.py ../../BookCrossing/Flag                         # Steps.lean: short ways to rearrange the digits of the tables

GA and GB are E/(3A). The bound with the smaller error term holds for m, n ≥ A/(2E), that is, for m, n ≥ 100.

`pruefe_mn.py` is independent of these programs. It reads `BookCrossing/Flag/Data.lean`, recomputes all cases of the inequality from the definitions in exact integers and prints the resulting bounds (about 15 seconds, only NumPy).
