# Enumeration for K_{6,n}

These programs check the values of ν₃(K_{6,n}) in Theorem 1(a) of the paper a second time: ν₃(K_{6,n}) = U(n) with U(n) = 3⌊(n − 1)(n − 2)/6⌋ for n ≤ 3, for n = 12, 15 and for all n ≥ 18, and ν₃(K_{6,n}) is 1 less for n = 4, …, 9, 13, 14, 16, 17 and 2 less for n = 10, 11. They are not needed for the formal proof, in which the Lean kernel carries out its own searches. Before the formal proof was found, the values for n < 303 relied on these programs.

The programs list all multisets of n types with cost at most (n − 1)(n − 2)/2 up to symmetry, for n = 2, 3, …, 24, and count those without a good triple. From n = 22 on every multiset in the list contains a good triple. If such a triple is removed, the cost decreases by at least U(n) − U(n − 3), so an induction gives the values for all n.

**First program** (C++, called by Python; about 8 minutes for the values and drawings, 25 seconds for the lists):

    g++ -O3 -march=native -pthread -o enum2 enum2.cpp
    g++ -O3 -march=native -pthread -o enum3 enum3.cpp
    python3 exakt.py 6 3 24          # values with drawings (enum2), also writes the matrix of costs and the symmetries
    ./enum3 4374 72 24 d63 2         # lists for all n, multisets without good triple

**Second program** (Python with NumPy, about 35 seconds). It computes the costs from the definition of a crossing, extends a multiset only by an element with the largest share of the cost and recognizes equal multisets by a fingerprint:

    python3 zweite_aufzaehlung_k6.py 24

**Third program** (Rust, in `rust`, about one minute). It counts the costs from the positions of the vertices and always adds the element with the largest cost last:

    cd rust && cargo build --release
    target/release/probe frei 24     # multisets without good triple, output in frei.log
    target/release/probe alle 27     # all multisets with cost at most (n − 1)(n − 2)/2, output in alle.log

All programs give the same numbers for every n, see `aufzaehlung_6_3.txt`, `aufzaehlung_6_3_zweites_programm.txt` and the files in `rust`. For n = 4 and n = 5 the least cost is 1 and 4, but the crossing number is 2 and 5, because the types in a gap cannot be ordered such that all pairs attain their minimum. `exakt.py` checks this for all multisets with these costs.

**Drawings:** `zeichnungen_6_3.jsonl` contains a drawing with the least number of crossings for every n ≤ 24. `python3 zeichnungen_pruefen.py zeichnungen_6_3.jsonl` counts the crossings from the definition.
