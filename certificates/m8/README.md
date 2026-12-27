# Certificates for m = 8 (directory `m8`)

These programs were used to find the integer functions in `BookCrossing/K8/Data1.lean` and `Data2.lean`, the vectors in `BookCrossing/K8/Vectors.lean` and the data in `BookCrossing/K8/Exact`. They are not needed for checking anything: the Lean kernel verifies the data without any assumption about their origin. The programs are research code with German comments. NumPy and SciPy are needed, for the directory `genau` also SCS, for the directory `suche` a processor with AVX-512.

## Independent check

    python3 pruefe_k8.py ../../BookCrossing/K8        # in the ZIP archive ../../lean/BookCrossing/K8

`pruefe_k8.py` does not use any of the other programs. It reads the Lean files, recomputes the numbers of crossings from the positions of the vertices and tests the following statements in exact integers (about 40 seconds, only NumPy):

1. the 48 clusters of optimal types,
2. every type has at least 7 crossings with every good triple, all types with exactly 7 crossings are in the short list of 249 types, and all types with exactly 8 crossings are in this list or among 196 further types,
3. the inequalities of both certificates for all pairs of types, and the inequality for the diagonal,
4. the table of bounds for lists without a good triple in `Low.lean`,
5. the vectors for lists in which all types except for one belong to the short list,
6. the final step for all n ≥ 39 and the bound for all n.

For the short list there is a second program:

    python3 genau/pruefe_genau.py ../../BookCrossing/K8

`genau/pruefe_genau.py` tests the finite computations for the short list in the same way (10 seconds, only NumPy): the smaller list of 145 types, the three products, the 27 quadratic forms and the search through all lists of up to 8 types with small cost. It reads `Short.lean` and `Exact/*.lean`.

`zeichnung8.py` builds the drawings with 1, 3 or 2 crossings less than the general construction for n = 4 to 40 and counts their crossings by the definition. It also contains the three better drawings for n = 21, 22 and 23 with 439, 486 and 535 crossings. They were found by a local search (`suche/gibbs8.cpp`), so there is no proof that they are optimal.

## Lists without a good triple (directory `suche`)

The 2592 good triples form 48 clusters X x Y x Z with 3, 6 and 3 types. If a list contains no good triple, the sum of W(s,t) over all pairs is nonnegative, where W = 1 for two types in the same part of a cluster, W = -1 for two types in different parts of the same cluster, and W = 0 otherwise. Each of the two certificates consists of eight functions U on the set of all 52 488 types, and P(s,t) is the sum of U(hs) U(ht) over these functions and over the 96 symmetries h (rotations, reflection, permutations of the pages).

    g++ -O3 -march=native -fopenmp -shared -fPIC paarp.cpp -o paarp.so
    g++ -O3 -march=native -shared -fPIC paarh.cpp -o paarh.so
    python3 lies_lean.py ../../../BookCrossing/K8                # reads both certificates: lang.pkl, kurz.pkl, and as real functions start_lang.pkl, start_kurz.pkl

    GRENZE=0.12 python3 straf3.py start_kurz.pkl "44:-0.6667,41:-0.6667,38:-2.5,35:-4.5" -0.5 0.0002 8 neu.pkl 1000 100
    python3 rund2.py neu.pkl 12 rund.pkl 0.00012 120             # rounding to 12 bits, step by step (5 minutes)
    python3 exakt8.py rund.pkl neu_exakt.pkl                     # exact check of all pairs, computes the best integers

    python3 lean39.py lang.pkl kurz.pkl K8                       # writes all files that depend on the certificates

`straf3.py` minimizes the sum of the squares of all violations of the inequalities, with multipliers for the violated pairs. The second argument contains pairs n:E, that is, the lengths n of the lists and the bounds E for c - 7/6 n (n - 3) that are required, the third one is the constant for n → ∞. The search has to start from functions that are not too far away from a solution. With random functions it did not converge. We first solved the problem for a small set of types with an interior point method and added types and lengths step by step.

`lean39.py` reproduces the files in `BookCrossing/K8` exactly (except for `Better`, `Exact`, `Near`, `Opt`, `Remove`, `Short`, `Triples` and `Vectors`). `cluster.py` and `wterm.py` compute the clusters and the term W from `klassen.pkl` and `namen.pkl` (written by `gram1.py` and `gram2.py`), `optliste.py` the list in `Opt.lean`.

## Lists with one type outside of the short list

    K8=../../../BookCrossing/K8 python3 vektoren.py 0 10         # the same with 1 and 2: vectors of length 10, one file for every missing part of the cluster
    K8=../../../BookCrossing/K8 python3 runde_vektoren.py 12 Vectors.lean

The three files `vektoren_*_10.npz` are the ones that were used. With them `runde_vektoren.py` reproduces `Vectors.lean` exactly.

## Short list (directory `genau`)

For the short list of 249 types the least number of crossings is found by induction on n.

    python3 falten.py                             # 145 types remain without dominated types; three products of types that can be removed together
    python3 sdp27.py                              # 27 semidefinite programs, one for every choice of a missing factor (SCS, about 20 seconds each)
    python3 runde27.py                            # integer vectors, zert27.json
    g++ -O3 -march=native -o gew8 gew8.cpp
    python3 lean_genau.py K8                      # Exact/*

The files `liste.npz` (the short list), `gefaltet.npz`, `produkte.json` and `zert27.json` are the ones that were used.
