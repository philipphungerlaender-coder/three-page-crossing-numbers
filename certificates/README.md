# Certificates of the formal proof

These programs were used to find the integer functions in the Lean files `BookCrossing/K5/Data1.lean`, `K5/Data2*.lean`, `K7/Data1.lean`, `K7/Data2*.lean`, `K8/Data1.lean`, `K8/Data2.lean`, `K8/Vectors.lean`, `K9/Data.lean`, `K9/Opt.lean`, `K9/Short.lean`, `K9/Vectors.lean`, `K9/Exact/`, `Flag/Data.lean`, `Stable/SmallData.lean` and `OnePage/Data4.lean` to `Data8.lean`, and the lists in `K6/Exact/`, `K5/Core.lean`, `K7/Core.lean` and `Stable/Data.lean`. They are not needed for checking anything: the Lean kernel verifies the data without any assumption about their origin. The programs are research code with German comments. Run them in an empty working directory; every program writes its result there. NumPy, SciPy, python-flint, mpmath and, for m = 9, Clarabel are needed.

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

The programs for the certificate and for multisets with one or two types outside of the short list F₀ are in `m9/suche`, the ones for the short list F₀ in `m9/kurz`.

The certificate consists of functions on the one-page types, two terms for the clusters and two inequalities for the diagonal. `suche/sqpw.py` finds it numerically: it keeps a matrix of low rank and solves a sequence of quadratic programs, in which the violated pairs of types are added step by step. `suche/runde9.py` rounds the functions and checks all pairs exactly. `suche/nahform.py` finds the vectors for multisets with one or two types outside of F₀, and `suche/lean_daten.py` writes `K9/Data.lean`, `K9/Opt.lean`, `K9/Short.lean` and `K9/Vectors.lean`. The calls are listed in [`m9/suche/README.md`](m9/suche/README.md). The two numerical solutions are included. With them the last three programs reproduce the four Lean files exactly in a few seconds.

`kurz/kurz.py` reads F₀ and the 65 classes of its types from `K9/Vectors.lean`, computes the least costs between the classes and writes the files in `K9/Exact` except `Facts1.lean`: the three quadratic forms (with Clarabel) and the parts of the search. It reproduces these files exactly:

    cd kurz && g++ -O2 -o gewicht gewicht.cpp && python3 kurz.py ../../../BookCrossing/K9

`m9/pruefe_k9.py` is independent of these programs. It reads the Lean files, recomputes the numbers of crossings from the positions of the vertices and tests all statements of the proof in exact integers: the clusters, the inequality for all pairs of types, the two inequalities for the diagonal, the crossings of every type with the good triples, the short list with its quadratic forms and the search, the vectors for the types outside of F₀, and finally the bounds for all n ≥ 15 (about half a minute, only NumPy).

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

## m = 5 and m = 7, exact values for large n (directory `m57`)

`python3 mkcore.py` and then `python3 schreibe.py 5` and `python3 schreibe.py 7` write the lists in `K5/Core.lean` and `K7/Core.lean`: the types with equality in the inequality of case 2, the images of the six types of the drawings, and the maps that replace all other types.

`pruefe_werte.py` and `pruefe_k57.py` are independent of these programs and of each other. They read the Lean files, recompute the numbers of crossings from the positions of the vertices and check all finite statements in the proof of the exact values in exact integers. `pruefe_werte.py` also tests the inequality of case 1 for m = 5 (for m = 7 this is done by `m7/pruefe_k7.py`), computes the least cost of a list of the six types for every remainder of n modulo 114 and 982, compares it with the formulas for f₅(n) and f₇(n), and counts the crossings of the drawings for n ≤ 40.

## m = 8 (directory `m8`)

The programs for the certificates for long lists and for the vectors are in `m8/suche`, the ones for lists of 16 to 38 types in `m8/listen`, the ones for lists of 4 to 15 types in `m8/laengen`, and the ones for the short list in `m8/genau`. The steps are described in [`m8/README.md`](m8/README.md).

Four programs are independent of these. They read the Lean files in `BookCrossing/K8`, recompute the numbers of crossings from the positions of the vertices and test everything in exact integers (only NumPy).

- `m8/pruefe_k8.py` (about 40 seconds) tests all inequalities of the two certificates for lists of at least 39 types, for all pairs of types. It also checks the good triples, the crossings of every type with them, the vectors for lists with one type outside of the short list, the bounds for lists without a good triple with at least 39 types, the costs of the lists of types for n ≤ 23 and the final step for all n.
- `m8/laengen/pruefe_len.py` (about ten minutes) tests the bounds for lists of 4 to 15 types: the certificates for all types, the roots, the sets of types and their certificates, and the certificates for lists of eight types with m = 5.
- `m8/listen/pruefe_listen.py` (about one minute) tests the bounds for lists of 16 to 38 types: the two certificates for all types, the two sets of page functions, the seventeen certificates for them, the short list for every root, the case distinctions and all local certificates.
- `m8/genau/pruefe_genau.py` (about 10 seconds) checks the finite computations for the short list: the 145 types that remain, the three products, the 27 quadratic forms and the searches.

`m8/zeichnung8.py` counts the crossings of the drawings of K_{8,n}.

## m = 4, 7, 10, 13, … (directory `one`)

The better drawings for these m do not need a certificate. `pruefe_familie.py` counts their crossings from the definition for m ≤ 19 and n ≤ 30, checks the weights for n → ∞, and counts the crossings of the drawings for m = 8 and n ≤ 30.

`feste_m.py` (a few seconds) belongs to the open questions in the paper, not to a theorem. For fixed m = 3a + 1 and n → ∞ it extends the six types for m = 7 to 2a + 2 types, solves the linear equations for their weights in exact fractions and tests a necessary condition for optimality for all types. `pruefe_frage4.py` (less than a second) checks the short argument there which shows that the constant in Theorem 5 is not optimal for any m ≥ 10.

## All m and n (directory `mn`)

The programs are in `mn/programs`. The steps are described in [`mn/README.md`](mn/README.md).

`mn/pruefe_mn.py` is independent of these programs. It reads `BookCrossing/Flag/Data.lean`, recomputes all cases of the inequality from the definitions in exact integers and prints the resulting bound (less than half a minute, only NumPy).

## Four to eight pages (directory `one_page`)

The programs that were used to find `BookCrossing/OnePage/Data4.lean` to `Data8.lean` and the steps are described in [`one_page/README.md`](one_page/README.md).

`one_page/pruefe_eine_seite.py` is independent of these programs. It reads the five files, recomputes the crossings from the positions of the vertices and tests all 655 360 cases for each number of pages in exact integers (about 15 seconds, only NumPy).

## Every number of pages (directory `order`)

Theorem 8 does not need a certificate. `order/pruefe_satz_8a.py`, `order/pruefe_satz_8c.py` and `order/pruefe_satz_8d.py` test the steps of the printed proofs in exact arithmetic (a few seconds, no library needed). See [`order/README.md`](order/README.md).

## Four pages and small fixed m (directory `four_pages`)

These files belong to an open question in the paper, not to a theorem: drawings of K_{9,n}, K_{10,n} and K_{13,n} on four pages that are better than the drawing of de Klerk, Pasechnik and Salazar by a constant factor. `four_pages/constants.py` counts their crossings from the definition. See [`four_pages/README.md`](four_pages/README.md).

## Large m and n (directory `stable`)

The independent checks (`pruefe_stable.py`, `pruefe_zaehlformel.py`, `pruefe_lokal.py`, `pruefe_identitaet.py`, `pruefe_stern.py`, `pruefe_kante.py`, `pruefe_klassen.py`, `pruefe_rest.py`) and the programs that write the data in `BookCrossing/Stable` are described in [`stable/README.md`](stable/README.md).
