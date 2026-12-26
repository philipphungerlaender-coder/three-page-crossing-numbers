# Certificate for m = 8 (directory `m8`)

These programs were used to find the integer functions in `BookCrossing/K8/Data.lean` and the data in `BookCrossing/K8/Exact`. They are not needed for checking anything: the Lean kernel verifies the data without any assumption about their origin. The programs are research code with German comments. NumPy and SciPy are needed, for the directory `genau` also SCS.

## Independent check

    python3 pruefe_k8.py ../../BookCrossing/K8        # directory with Data.lean, in the ZIP archive ../../lean/BookCrossing/K8

`pruefe_k8.py` does not use any of the other programs. It reads the Lean files, recomputes the numbers of crossings from the positions of the vertices and tests the inequality for all pairs of types in exact integers. It also checks the 48 clusters of optimal types, that every type has at least 7 crossings with every good triple, that all 233 types with exactly 7 crossings are in the short list, and the number 198 (a few seconds, only NumPy).

    python3 genau/pruefe_genau.py ../../BookCrossing/K8

`genau/pruefe_genau.py` tests the finite computations for the short list in the same way (10 seconds, only NumPy): the smaller list of 145 types, the three products, the 27 quadratic forms and the search through all lists of up to 8 types with small cost. It reads `Short.lean` and `Exact/*.lean`.

`zeichnung8.py` builds the drawings with 1, 3 or 2 crossings less than the general construction for n = 4 to 40 and counts their crossings by the definition. It also contains the three better drawings for n = 21, 22 and 23 with 439, 486 and 535 crossings. They were found by a local search (`suche/gibbs8.cpp`), so there is no proof that they are optimal.

## Lists without a good triple (directory `suche`)

The 2592 good triples form 48 clusters X x Y x Z with 3, 6 and 3 types. If a list contains no good triple, the sum of W(s,t) over all pairs is nonnegative, where W = 1 for two types in the same part of a cluster, W = -1 for two types in different parts of the same cluster, and W = 0 otherwise. So the term (3/20) W can be added to the usual inequality, and there is some slack for all pairs.

    for f in sep sepw; do g++ -O3 -march=native -fopenmp -shared -fPIC $f.cpp -o $f.so; done
    g++ -O3 -march=native -shared -fPIC hess.cpp -o hess.so

    gram1.py, gram2.py                                      # types and good triples (klassen.pkl, namen.pkl)
    numerisch.py out.npz SECONDS STEP start.npz 0.15 0.0025 0.5    # numerical solution: interior point method and quadratic programs, pairs are added step by step
    runde.py numerisch198.npz zertifikat198.pkl 16 36       # rounding and exact check of all pairs (a few seconds), prints GILT
    lean198.py zertifikat198.pkl K8                         # Data.lean
    optliste.py                                             # the 72 x 8 optimal types with their cluster and part, for Opt.lean

`cluster.py` and `wterm.py` compute the clusters and the term W. The other files are used by `numerisch.py`. `numerisch198.npz` is the numerical solution that was used, and `zertifikat198.pkl` is the certificate in the Lean file. `lok_frei.cpp` is a local search for solutions without good triples.

## Lists of types that have exactly 7 crossings with a good triple (directory `genau`)

All these types lie in a short list of 249 types. For this list the least number of crossings is found by induction on n.

    python3 falten.py                             # 145 types remain without dominated types; three products of types that can be removed together
    python3 sdp27.py                              # 27 semidefinite programs, one for every choice of a missing factor (SCS, about 20 seconds each)
    python3 runde27.py                            # integer vectors, zert27.json
    g++ -O3 -march=native -o gew8 gew8.cpp
    python3 lean_genau.py K8                      # Near*, Diag_*, Exact/*

The files `liste.npz` (the short list), `gefaltet.npz`, `produkte.json` and `zert27.json` are the ones that were used.
