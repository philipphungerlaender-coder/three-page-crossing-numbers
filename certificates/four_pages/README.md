# Four pages and small fixed m

These files belong to the last open question of the paper: Is the drawing of de Klerk, Pasechnik and Salazar asymptotically optimal for every number k ≥ 4 of pages? They are not part of a proof. For four pages, fixed m and n → ∞, a local search found drawings of K_{m,n} that are better by a constant factor for m = 9, 10 and 13, but none for m = 8, 11 and 12.

    python3 constants.py drawings.txt

counts the crossings of the drawings in `drawings.txt` from the definition (a few seconds, only the standard library) and computes an upper bound for the limit of ν₄(K_{m,n})/n² for n → ∞. For this bound every vertex of the larger part is replaced by L copies next to each other with the same pages, and L → ∞.

| m | n | crossings | limit at most | drawing of de Klerk, Pasechnik and Salazar | factor |
|---|---|---|---|---|---|
| 9 | 40 | 1004 | 569/800 = 0.71125 | 3/4 | 0.9483 |
| 9 | 60 | 2350 | 1699/2400 ≈ 0.70792 | 3/4 | 0.9439 |
| 10 | 50 | 2222 | 97/100 = 0.97 | 1 | 0.9700 |
| 13 | 45 | 3439 | 1513/810 ≈ 1.86790 | 15/8 | 0.9962 |

`ksearch.cpp` is the search program. It is the program `../stable/search/nsearch.cpp` for an arbitrary number of pages: a vertex is removed and inserted again with exact heat-bath probabilities, and the temperature decreases. It starts from the drawing of de Klerk, Pasechnik and Salazar. `results.txt` lists all pairs that were tested.

    g++ -O3 -march=native -DK=4 -o ksearch ksearch.cpp
    ./ksearch 9 60 160 1 1.2 0.2 100          # m n seconds seed and the parameters that were used for all pairs
