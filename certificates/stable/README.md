# Large m and n (directory `stable`)

These programs belong to the theorems about large m and n: for which m and n the drawing of de Klerk, Pasechnik and Salazar is optimal (Theorem 1(c) of the paper), the structure of almost optimal drawings (Theorem 1(e)), and the exact value (Theorem 2). They are proved in Sections 5 and 6. They concern the finite data in `BookCrossing/Stable` and `BookCrossing/Quad` and the drawings in `BookCrossing/One` and `BookCrossing/Ratio`. They are not needed for checking anything: the Lean kernel verifies the data without any assumption about their origin. The programs need Python 3 and, except for `pruefe_zaehlformel.py`, `pruefe_lokal.py`, `pruefe_identitaet.py`, `pruefe_stern.py`, `pruefe_kante.py`, `pruefe_klassen.py`, `pruefe_rest.py`, `small_data.py`, `search/compare.py`, `search/five.py`, `search/gain.py` and `search/start.py`, NumPy. Some comments and names are German.

## Independent checks

    python3 pruefe_stable.py ../../BookCrossing          # in the ZIP archive ../../lean/BookCrossing
    python3 pruefe_zaehlformel.py
    python3 pruefe_lokal.py
    python3 pruefe_identitaet.py
    python3 pruefe_stern.py
    python3 pruefe_kante.py
    python3 pruefe_klassen.py
    python3 pruefe_rest.py

`pruefe_stable.py` (about 20 seconds) reads `Flag/Data.lean`, `Stable/Data.lean` and `Stable/SmallData.lean` and tests in exact integers:

1. The certificate for all m and n holds with equality exactly for the 3032 patterns in the lists `D1`, …, `D4`. These are the 1461 drawings of K_{3,4} up to symmetry with equality. For all other drawings the sum is at least 1 218 692.
2. If one vertex of a drawing in `D1` (1241 drawings up to symmetry) is replaced by two neighbouring vertices with the same pages, the larger drawing contains a K_{3,4} with a positive sum, for a suitable choice of the vertex. For the drawings in `D2` (104) it contains a K_{3,4} with a positive sum or from `D1`.
3. The sum of the second certificate is 0 for the drawings in `D4` (19) and at least 44 for the drawings in `D3` (97).
4. `D4` consists exactly of the drawings of K_{3,4} that are contained in the drawings of de Klerk, Pasechnik and Salazar.

It does not use the witnesses that are stored in `Stable/Data.lean`, and none of the programs below.

`pruefe_zaehlformel.py` (40 seconds) belongs to the written proof in Sections 5 and 6 of the paper. It computes the numbers Δ(Q) for all positions of two vertices of each part, without and with an inverted pair, compares the exact formula for the number of crossings (with the formulas for the words and for V(e)) with a direct count for 3000 random drawings, and tests the lower bound with the special edges at the two corners for 4000 further drawings, the inequality for pairs of cells in 597 870 cases, the bound for two vertices of A_0 that follows from it, the lemma about a vertex with a cell and a typical vertex in 69 984 cases and with cells at both corners in 41 472 cases, the bounds for the words of two vertices of A_0 in 707 472 cases, the lemma about the sizes of the classes for all |β_0|, |β_1| ≤ 40 and all n up to the bound in Theorem 2(b), and the numbers in the proof of the lemma about the sizes for i = 3: the words of two vertices of A_1 for up to eleven wrong edges of each kind, the costs of two vertices of A_1 in 66 429 cases, and the sums over all pairs for up to 44 vertices.

`pruefe_lokal.py` (a second) belongs to the formal proof, which uses one inequality for two vertices of each part instead. It tests this inequality (`Quad/Local.lean`) for all 804 positions of the vertices in the seven sections of the line and all 81 choices of the pages, 65 124 cases.

`pruefe_identitaet.py` (a few seconds) tests the identity for c in Section 5 for 1500 random drawings with all remainders of m and n. `pruefe_stern.py` (a second) compares the formula for the crossings at one vertex in Section 5 with a direct count in 3000 random cases. `pruefe_kante.py` (with `chk.py`, a second) compares the number of crossings on a single wrong edge with a direct count.

`pruefe_klassen.py` (10 seconds) belongs to Theorem 2(a) for m ≡ 1 (mod 3). It computes the costs of the types s_0, …, s_4, t_z and v from the definition and the changes if the edges between A_1 and a vertex at the end of B_0 or at the beginning of B_1 are moved to page 0. Then it counts the crossings of 3000 random drawings and compares them with the formula in the proof, and of the best drawings for all m ≤ 13, all n ≤ 40 and all i, k and l (30 004 cases) and compares them with U(m,n) − g_{i,k,l}(m,n). It also tests the table of the sizes, the simple formula for g(m,n) for n ≤ 2m + 3 and all m ≤ 61, and for m = 4 and n < 200 that U(m,n) − g(m,n) is the value of de Klerk, Pasechnik and Salazar.

`stairs.py` (a few seconds) belongs to the last statement in Theorem 2(b) and to the first open question. It constructs drawings for m ≡ 1 (mod 3) in which one class of the larger part has ⌊n/3⌋ − 3 vertices and further edges between A_1 and its neighbours are changed. It compares two formulas for their crossings with a direct count, 200 random drawings each, and computes from which n on they are better than U(m,n) − g(m,n), for m = 10, 13, 16, 19, 22 and 121. The smallest examples for small m are K_{10,112}, K_{13,183}, K_{16,262}, K_{19,367} and K_{22,478}.

`pruefe_rest.py` (a second) counts the crossings of the drawings in `zeichnungen_rest.txt`, which were found by a local search. For K_{7,7}, for m, n ∈ {11, 14} and for K_{11,17}, K_{11,20}, K_{14,17} and K_{14,20} they have fewer than U(m,n) − g(m,n) crossings (for K_{7,7} there are 22 instead of 23), so the formula for large m and n does not hold for these small numbers. The drawings of K_{10,n} for n = 28, 30, 31, 34, 37, 40, 43, 46, K_{13,48}, K_{16,64} and K_{19,85} have exactly U(m,n) − g(m,n) crossings, and there i = 0 in the definition of g is not sufficient.

## How the Lean files were written

    python3 stable_data.py ../../BookCrossing ../../BookCrossing            # Stable/Data.lean, Stable/Zero0.lean to Zero4.lean, Quad/LocalCheck0.lean, Quad/LocalCheck1.lean, about 20 seconds
    python3 small_data.py ../../BookCrossing/Stable                         # SmallData.lean

Both programs give the files character for character. `stable_data.py` computes the patterns with equality from `Flag/Data.lean` and searches for the witnesses. `kleines_zertifikat.json` contains the second certificate: 33 functions with values from −3 to 3 and positive integer weights, A = 864. It was found by a small semidefinite program for the 116 drawings of K_{3,4} that remain after step 2 above, and by rounding.

| File | Contents |
|---|---|
| `zertifikat.py` | reads the integer functions from a Lean file and computes the sums over the 144 ways to name the vertices |
| `muster.py` | patterns as in `Stable/Data.lean`, drawings of K_{3,4} up to symmetry, doubled vertices |

## Search for better drawings (directory `search`)

`nsearch.cpp` is a local search that starts from the drawing of de Klerk, Pasechnik and Salazar or from a given drawing. `gain.py` computes the numbers g_{i,k,l}(m,n) and g(m,n) of Theorem 2 of the paper, and `start.py` writes the two best drawings with i = 0 in the proof of Theorem 2(a). The tables compare the search with g(m,n):

- `results.txt`: 59 pairs, start from the drawing of de Klerk, Pasechnik and Salazar
- `results_start.txt`: 71 pairs with m ≡ 1 (mod 3) and n > 2m, start from the best drawing with the types s_0, …, s_4 of Section 3 of the paper (`five.py`)
- `results_gain.txt`: 105 pairs with m ≡ 1 (mod 3) and larger n, start from the drawings of `start.py`

`compare.py` compares all pairs with m ≡ 1 (mod 3) and m ≤ n in these tables with g(m,n). There are 207 such pairs, with m = 10, 13, 16, 19, 22 and n up to 101, 110, 96, 108, 105, respectively. In all of them the least number of crossings that the search found is exactly U(m,n) − g(m,n).

In three cases (K_{13,43}, K_{13,46} and K_{16,49}), in which the search started from the drawing of de Klerk, Pasechnik and Salazar, it did not reach this value within 160 seconds, but it did with other starting drawings. For the other m and n it found better drawings only for some small m and n with the remainder 2, see `pruefe_rest.py` above, and for K_{8,12} (Theorem 3(c)).

    g++ -O3 -march=native -o nsearch nsearch.cpp
    ./nsearch 16 17 70 1 -99999 1.2 0.2 100
    ./nsearch 16 48 8 1 -99999 0.7 0.2 100 16 15 1 1 15 1     # starts from the drawing with these multiplicities, see the top of the file
    python3 start.py 16 48 drawing && ./nsearch 16 48 8 1 -99999 0.7 0.2 100 drawing_0
    python3 five.py 16,17
    python3 gain.py 16,17 16,48
