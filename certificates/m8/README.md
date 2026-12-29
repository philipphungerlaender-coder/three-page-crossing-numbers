# Certificates for m = 8 (directory `m8`)

These programs were used to find the integer functions in `BookCrossing/K8/Data1.lean` and `Data2.lean`, the vectors in `BookCrossing/K8/Vectors.lean` and the data in the directories `Exact`, `Small`, `Small1` and `Len` of `BookCrossing/K8` and in `BookCrossing/K5/Eight`. They are not needed for checking anything: the Lean kernel verifies the data without any assumption about their origin. The programs are research code with German comments. NumPy and SciPy are needed, for the directory `genau` also SCS, for the directories `suche`, `listen` and `laengen` a processor with AVX-512.

## Independent check

    python3 pruefe_k8.py ../../BookCrossing/K8        # in the ZIP archive ../../lean/BookCrossing/K8

`pruefe_k8.py` does not use any of the other programs. It reads the Lean files, recomputes the numbers of crossings from the positions of the vertices and tests the following statements in exact integers (about 40 seconds, only NumPy):

1. the 48 clusters of optimal types,
2. every type has at least 7 crossings with every good triple, all types with exactly 7 crossings are in the short list of 249 types, and all types with exactly 8 crossings are in this list or among 196 further types,
3. the inequalities of both certificates for all pairs of types, and the inequality for the diagonal,
4. the table of bounds for lists without a good triple in `Low.lean`, for at most 3 and for at least 39 types,
5. the vectors for lists in which all types except for one belong to the short list,
6. the numbers of crossings of the drawings for n ≤ 23 and the final step for all n.

There are three further programs:

    python3 laengen/pruefe_len.py ../../BookCrossing/K8
    python3 listen/pruefe_listen.py ../../BookCrossing/K8
    python3 genau/pruefe_genau.py ../../BookCrossing/K8

`laengen/pruefe_len.py` tests the bounds for lists of 4 to 15 types without a good triple in the same way (about ten minutes, only NumPy). It reads all files in `Len` and `../K5/Eight`: for every length the certificate for all types, the roots, the sets of types and the certificates for the sets, and the 25 certificates for lists of eight types with m = 5. With names of the directories (`N456`, `N7`, …, `N15`, `Eight`) as further arguments it only tests these.

`listen/pruefe_listen.py` does this for lists of 16 to 38 types (about one minute, only NumPy). It reads all files in `Small` and `Small1`: the two certificates for all types, the seventeen certificates for the two sets of page functions, the case distinctions for every root and all local certificates.

`genau/pruefe_genau.py` tests the finite computations for the short list in the same way (10 seconds, only NumPy): the smaller list of 145 types, the three products, the 27 quadratic forms and the search through all lists of up to 8 types with small cost. It reads `Short.lean` and `Exact/*.lean`.

`zeichnung8.py` builds the drawings with seven types for all n ≥ 4 and the ones with nine types for 4 ≤ n ≤ 23, and counts all crossings from the definition. The better one of the two is optimal for every n. A local search (`suche/gibbsg.cpp`, only with vertices in the gaps 0 and 4) reaches these numbers of crossings for 8 ≤ n ≤ 24 and nothing smaller.

## Lists without a good triple (directory `suche`)

The 2592 good triples form 48 clusters X x Y x Z with 3, 6 and 3 types. If a list contains no good triple, the sum of W(s,t) over all pairs is nonnegative, where W = 1 for two types in the same part of a cluster, W = -1 for two types in different parts of the same cluster, and W = 0 otherwise. For lists of at least 39 types there are two certificates. Each of them consists of seven functions U on the set of all 52 488 types, and P(s,t) is the sum of U(hs) U(ht) over these functions and over the 96 symmetries h (rotations, reflection, permutations of the pages).

    g++ -O3 -march=native -fopenmp -shared -fPIC paarp.cpp -o paarp.so
    g++ -O3 -march=native -shared -fPIC paarh.cpp -o paarh.so
    python3 lies_lean.py ../../../BookCrossing/K8                # reads both certificates: lang.pkl, kurz.pkl, and as real functions start_lang.pkl, start_kurz.pkl

    GRENZE=0.12 python3 straf3.py start_kurz.pkl "44:-0.6667,41:-0.6667,38:-2.5" -0.5 0.0002 8 neu.pkl 1000 100
    python3 rund2.py neu.pkl 12 rund.pkl 0.00012 120             # rounding to 12 bits, step by step (5 minutes)
    python3 exakt8.py rund.pkl neu_exakt.pkl                     # exact check of all pairs, computes the best integers

    python3 lean_gross.py lang.pkl kurz.pkl K8                   # writes all files that depend on the certificates

`straf3.py` minimizes the sum of the squares of all violations of the inequalities, with multipliers for the violated pairs. The second argument contains pairs n:E, that is, the lengths n of the lists and the bounds E for c - 7/6 n (n - 3) that are required, the third one is the constant for n → ∞. The search has to start from functions that are not too far away from a solution. With random functions it did not converge. We first solved the problem for a small set of types with an interior point method and added types and lengths step by step.

`lean_gross.py` reproduces the files `Data1`, `Data2`, `Cert`, `Facts`, `Tests`, `C_*` and `D_*` in `BookCrossing/K8` exactly. It also writes a version of `Low.lean`, in which the numbers for n < 39 come from these two certificates alone. `cluster.py` and `wterm.py` compute the clusters and the term W from `klassen.pkl` and `namen.pkl` (written by `gram1.py` and `gram2.py`), `optliste.py` the list in `Opt.lean`.

## Lists of 16 to 38 types (directory `listen`)

The types are described by the gap and by a sequence of eight pages. The bounds need three steps.

1. One certificate for all types shows that a list of 16 to 22 types has enough crossings if it contains a type whose sequence does not belong to a set of 1890 sequences (164 up to reversal and permutations of the pages, file `D2.txt`), and a second one does the same for 23 to 38 types and a set of 1302 sequences (114 up to symmetry, file `D1.txt`).
2. For lists with types from the set there is one certificate for every length from 16 to 22 (`Small1`), and there are ten certificates for the lengths 23, 24, 25, 26, 27 to 28, 29, 30 to 31, 32, 33 to 35 and 36 to 38 (`Small`). If a list has too few crossings, it contains a type (the root) such that all other types belong to a short list that depends only on the root.
3. For every root and every part of its cluster that can be missing, a binary tree of cases is searched. Every branching distinguishes whether at most k or more than k types of the list belong to a set A. For every leaf there is a local certificate in integers. It uses squares, products (z + a)(z + a - 1) ≥ 0 for integers z, and products of (number of types in A) - k with nonnegative functions.

The programs are called as follows. The variable `K8` contains the directory `BookCrossing/K8`, and `GENAU` the numbers n < 24 for which the exact value is proved.

    g++ -O3 -march=native -fopenmp -shared -fPIC paarp.cpp -o paarp.so
    g++ -O3 -march=native -shared -fPIC lokp.cpp -o lokp.so
    g++ -O3 -march=native -shared -fPIC lll.cpp -o lll.so
    export K8=../../../BookCrossing/K8 OMP_NUM_THREADS=1 GENAU=16,17,18,19,20,21,22,23

    python3 zert.py lies Small1/E19 start.pkl                                                 # certificate from the Lean files, as real functions (also Small1/Sep and so on)
    python3 zert.py suche start.pkl "19:-4.5:-4.5" D2.txt D2.txt 0.0002 8 neu.pkl 9 150       # search for the length 19 and the bound 7/6 n (n - 3) - 4.5
    python3 zert.py runde neu.pkl D2.txt x19.pkl 24 19                                        # integers, short lists for every root
    python3 baum.py x19.pkl 19 y19.pkl                                                        # trees and local certificates (between 30 seconds and 26 minutes for every length)
    python3 schreibe.py K8neu Small1 E19 x19.pkl y19.pkl                                      # writes K8neu/Small1/E19


`zert.py` minimizes the sum of the squares of all violations with multipliers for the violated pairs, as `suche/straf3.py` does. For a new length we started with the certificate for a neighbouring length and increased the bound in small steps. The sets of sequences were found in the same way: in the search for the certificates on all types, orbits with large multipliers were added to them (variable `NEU`). `schreibe.py` reproduces the files `Base`, `Sep`, `Data`, `Cert` and `Dead*` in `Small1` exactly. The local certificates depend on time limits in `baum.py`, so another run gives other numbers. For several roots we took the smallest of several solutions.

## Lists of 4 to 15 types (directory `laengen`)

For every length n from 7 to 15 there is one certificate for all types with three functions (four for n = 12). If a list of n types has too few crossings, it contains a type (the root) such that the slacks of the root and of the other types add up to at most a given number. So the other types belong to a list that depends only on the root. For most roots this list is contained, after a symmetry, in one of a few sets of at most 3300 types, and for each of these sets there is a certificate without a root: every list of n types of the set has enough crossings. The other roots (116 of 1588) have certificates of their own, in which the root is fixed. Most of these use products (z + a)(z + a - 1) ≥ 0 for integers z, and 24 roots need a case distinction: either all other types belong to a smaller set or at least one does not (16 roots), or a binary tree as for 16 to 38 types, in which at most k or at least k + 1 of the other types belong to a set (eight roots for n = 15).

    g++ -O3 -march=native -shared -fPIC mset.cpp -o mset.so
    export K8=../../../BookCrossing/K8 OMP_NUM_THREADS=1

    AU=5 WAU=0 KB=3 python3 gruppe.py start.pkl "12:-14" c.pkl               # certificate for all types: length 12, bound 7/6 n (n - 3) - 14, three functions; then in small steps up to -4.6
    AU=1 WAU=20 WIN=60 LAM=0.003 WG=0.35 python3 gruppe.py c.pkl "12:-4.6" w.pkl   # makes the lists of the roots shorter, writes w.pkl.w0, w.pkl.w1, ...
    AU=16 WAU=0 python3 gruppe.py w.pkl.w19 "12:-4.68" v12.pkl               # last step without violations
    BITS=12 python3 gruppen.py 12 v12.pkl k12.pkl 3300 20                    # integers with 12 bits, roots, sets and their certificates (10 to 60 minutes)
    python3 lean_len.py k12.pkl PROJECT                                      # writes PROJECT/BookCrossing/K8/Len/N12

    python3 lean_drei.py v456.pkl PROJECT                                    # one certificate for the lengths 4, 5 and 6, without any remaining roots
    python3 fuenf.py suche; python3 fuenf.py lean PROJECT                    # K_{5,8}: certificates with a fixed root for all types, writes BookCrossing/K5/Eight/Data.lean

`gruppe.py` starts from functions for a neighbouring length or from a certificate that `listen/zert.py lies` reads from the Lean files. `mset.cpp` contains the solver for sets of types, `faelle.py` the search for products and a chain of cases, and `zwei.py` the search for a binary tree of cases (with BAUM=1 RANG=12 T0=3 HOCH=0.3 ANZ=900 for `gruppen.py`). It first finds the tree and the products for a few hundred types of the list, and then extends every certificate to the whole list. Both use `listen/loeser.py` and `listen/baum.py`. We used 13 instead of 12 bits for n = 12, 14 and 15.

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
