# Certificates for four to eight pages

These programs were used to find the integers in the Lean files `BookCrossing/OnePage/Data4.lean` to `Data8.lean`. They are not needed for checking anything: the Lean kernel verifies the data without any assumption about their origin. The programs are research code with German comments. NumPy, SciPy and numba are needed.

## Independent check

`pruefe_eine_seite.py` does not use any of the other programs. It reads the Lean files, computes the crossings and the flags from the positions of the vertices and tests all 10 · 2^16 cases for each number of pages in exact integers (a few seconds per file, only NumPy):

    python3 pruefe_eine_seite.py ../../BookCrossing/OnePage/Data*.lean        # in the ZIP archive ../../lean/BookCrossing/OnePage/Data*.lean

## From the semidefinite program to the Lean file

    python3 aufstellen.py                          # inequalities of the semidefinite program (seconds, writes bedingungen.npz, 240 MB)
    python3 loesen.py 4 0.96 24 s4.npz             # numerical solution for k = 4, target 0.96/(4k^2), 24 functions per pattern
    python3 runden.py s4.npz Data4.lean            # rounding, exact check, Lean file (seconds)
    python3 vorlage.py 4 3 200 Pages4.lean         # Lean file for the kernel check, constant 3/200 = 0.015

`loesen.py` starts from random numbers and needs about half an hour on one core here. It writes intermediate results, and `runden.py` can be used at any time: it computes a valid certificate from every intermediate result, only the constant is smaller. With a further argument it starts from another solution, also for another number of pages:

    python3 loesen.py 5 0.935 24 s5.npz s4.npz

The directory `loesungen` contains the numerical solutions that were used, so `aufstellen.py` and `loesen.py` can be left out. Every run gives slightly different integers. Each result that passes the check is a valid certificate.

| k | target reached by the numerical solution, times 4k² | certificate B/(2A) | constant in the theorem |
|---|---|---|---|
| 4 | 0.980 | 0.0153081 | 153/10000 = 0.0153 |
| 5 | 0.935 | 0.0093421 | 467/50000 = 0.00934 |
| 6 | 0.880 | 0.0061034 | 61/10000 = 0.0061 |
| 7 | 0.830 | 0.0042295 | 211/50000 = 0.00422 |
| 8 | 0.790 | 0.0030778 | 307/100000 = 0.00307 |

For k = 4 the targets 0.99 and 1 seem to be out of reach with these functions. The estimate of the best possible value that `loesen.py` prints was about 0.98 there.

`aussagen.py` writes the file `Numbers.lean` with the final statements and the text for `Challenge.lean`:

    python3 aussagen.py "4:153/10000,5:467/50000,6:61/10000,7:211/50000,8:307/100000" Numbers.lean Challenge_Zusatz.lean

`listen.py` writes `Lists.lean`, the list of the terms for each of the ten cyclic orders.

## Files

- `geometrie.py`: cyclic orders, flags, terms and symmetries, with the same numbering as in the Lean files
- `aufstellen.py`: the 146 359 inequalities of the semidefinite program and its 15 matrices of size 640 (up to symmetry)
- `loesen.py`: augmented Lagrangian method with factors of low rank
- `runden.py`: rounds to integers of 16 bits and computes the weights and constants for every cyclic order by a linear program
