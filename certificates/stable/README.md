# Large m and n (directory `stable`)

These programs belong to the two theorems about large m and n: for which m and n the drawing of de Klerk, Pasechnik and Salazar is optimal (Theorem 1(c) and Section 9 of the paper), and the exact value (Theorem 2 and Section 10). They concern the finite data in `BookCrossing/Stable`, `BookCrossing/Full`, `BookCrossing/Sharp` and `BookCrossing/Value`. They are not needed for checking anything: the Lean kernel verifies the data without any assumption about their origin. The programs need Python 3 and, except for `pruefe_lokal.py`, `pruefe_lokal_frei.py`, `pruefe_identitaet.py`, `pruefe_stern.py`, `pruefe_kante.py`, `pruefe_zeichnungen_rest1.py`, `pruefe_rest.py`, `small_data.py` and `search/five.py`, NumPy. Some comments and names are German.

## Independent checks

    python3 pruefe_stable.py ../../BookCrossing          # in the ZIP archive ../../lean/BookCrossing
    python3 pruefe_lokal.py
    python3 pruefe_lokal_frei.py
    python3 pruefe_identitaet.py
    python3 pruefe_stern.py
    python3 pruefe_kante.py
    python3 pruefe_zeichnungen_rest1.py
    python3 pruefe_rest.py

`pruefe_stable.py` (about 20 seconds) reads `Flag/Data.lean`, `Stable/Data.lean` and `Stable/SmallData.lean` and tests in exact integers:

1. The certificate for all m and n holds with equality exactly for the 3032 patterns in the lists `D1`, …, `D4`. These are the 1461 drawings of K_{3,4} up to symmetry with equality. For all other drawings the sum is at least 1 218 692.
2. If one vertex of a drawing in `D1` (1241 drawings up to symmetry) is replaced by two neighbouring vertices with the same pages, the larger drawing contains a K_{3,4} with a positive sum, for a suitable choice of the vertex. For the drawings in `D2` (104) it contains a K_{3,4} with a positive sum or from `D1`.
3. The sum of the second certificate is 0 for the drawings in `D4` (19) and at least 44 for the drawings in `D3` (97).
4. `D4` consists exactly of the drawings of K_{3,4} that are contained in the drawings of de Klerk, Pasechnik and Salazar.

It does not use the witnesses that are stored in `Stable/Data.lean`, and none of the programs below.

`pruefe_lokal.py` (less than a second) tests the inequality for four vertices in `Full/Local.lean` for all 804 positions of the vertices in the seven sections of the line and all 81 choices of the pages, 65 124 cases. `pruefe_lokal_frei.py` (less than a second) does the same with the additional terms that are used for the exact value (`Sharp/Local.lean`, `Value/Local.lean`).

`pruefe_identitaet.py` (a few seconds) tests identity (19) of the paper for 1500 random drawings with all remainders of m and n. `pruefe_stern.py` (a second) compares formula (18) for the crossings at one vertex with a direct count in 3000 random cases. `pruefe_kante.py` (with `chk.py`, a second) compares the number of crossings on a single wrong edge, which is used for (21), with a direct count.

`pruefe_zeichnungen_rest1.py` (a few seconds) counts the crossings of the drawings for m ≡ 1 (mod 3) with 4 ≤ m ≤ 16 that prove the upper bounds in Theorem 2(a), and of the drawings after Theorem 2, which show that the factors 2 and 3 are best possible.

`pruefe_rest.py` (a second) counts the crossings of the drawings in `zeichnungen_rest.txt`, which were found by a local search: six drawings with fewer than U(m,n) crossings for m and n that leave the remainder 2 modulo 3, and eleven drawings for m ≡ 1 (mod 3), among them K_{13,39}, K_{16,48}, K_{19,64} and K_{19,67}, with one crossing less than the least value of formula (4) of the paper.

## How the Lean files were written

    python3 stable_data.py ../../BookCrossing ../../BookCrossing/Stable     # Data.lean, Zero0.lean to Zero4.lean, LocalCheck0.lean, LocalCheck1.lean, about 20 seconds
    python3 small_data.py ../../BookCrossing/Stable                         # SmallData.lean

Both programs give the files character for character. `stable_data.py` computes the patterns with equality from `Flag/Data.lean` and searches for the witnesses. `kleines_zertifikat.json` contains the second certificate: 33 functions with values from −3 to 3 and positive integer weights, A = 864. It was found by a small semidefinite program for the 116 drawings of K_{3,4} that remain after step 2 above, and by rounding.

| File | Contents |
|---|---|
| `zertifikat.py` | reads the integer functions from a Lean file and computes the sums over the 144 ways to name the vertices |
| `muster.py` | patterns as in `Stable/Data.lean`, drawings of K_{3,4} up to symmetry, doubled vertices |

## Search for better drawings (directory `search`)

`nsearch.cpp` is a local search that starts from the drawing of de Klerk, Pasechnik and Salazar. `five.py` computes the least value of formula (4) of the paper for m ≡ 1 (mod 3). `results.txt` compares both. In 40 of the 47 pairs in the table in which m or n leaves the remainder 1 modulo 3, the search found exactly this value and nothing better, in particular in all pairs in which the larger number is at most 2.6 times the smaller one. If the larger number is at most twice the smaller one, this value is U(m,n) − g(m,n) with the function g in Theorem 2. For K_{10,28}, K_{10,31}, …, K_{10,46} the search found one crossing less. In the other pairs it found U(m,n), except for small m or n with the remainder 2. For K_{13,43}, K_{13,46} and K_{16,49}, which are not in the table, it did not reach the value of the formula within 160 seconds.

`results_start.txt` contains 71 further runs for m ≡ 1 (mod 3) and n > 2m, in which the search starts from the drawing with the least value of formula (4). For all 38 pairs with n ≡ 2 (mod 3) it found nothing better. For the other n it found one crossing less in 20 of 33 pairs, if n is large enough compared with m.

    g++ -O3 -march=native -o nsearch nsearch.cpp
    ./nsearch 16 17 70 1 -99999 1.2 0.2 100
    ./nsearch 16 48 8 1 -99999 0.7 0.2 100 16 15 1 1 15 1     # starts from the drawing with these multiplicities, see the top of the file
    python3 five.py 16,17
