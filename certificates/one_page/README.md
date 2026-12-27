# Certificates for four to eight pages

These programs were used to find the integers in the Lean files `BookCrossing/OnePage/Data4.lean` to `Data8.lean`. They are not needed for checking anything: the Lean kernel verifies the data without any assumption about their origin. The programs are research code with German comments. NumPy, SciPy and a C++ compiler for a processor with AVX-512 are needed.

## Independent check

`pruefe_eine_seite.py` does not use any of the other programs. It reads the Lean files, computes the crossings and the flags from the positions of the vertices and tests all 10 · 2^16 cases for each number of pages in exact integers (a few seconds per file, only NumPy):

    python3 pruefe_eine_seite.py ../../BookCrossing/OnePage/Data*.lean        # in the ZIP archive ../../lean/BookCrossing/OnePage/Data*.lean

It prints the constant (kB + 2E)/(2kA) of the bound for all m and n and the number A/(2E), rounded up. From this number on the smaller error term holds.

## From the semidefinite program to the Lean file

    g++ -O3 -march=native -fopenmp -o loese loese.cpp
    python3 tafeln.py 4 4 k44.bin "[(2,2,1,1)]"                        # index tables (seconds)
    BAL=0.32 ZEIT=1800 AUS=20 ./loese k44.bin 32 4 0.9795 100000 s4.bin  # numerical solution for k = 4 pages, target 0.9795/(4k^2), at most 1800 seconds
    python3 runden.py s4.bin 200 24 Data4.lean                         # rounding with 24 functions per pattern, exact check, Lean file (seconds)
    python3 vorlage.py 4 153 10000 200 Pages4.lean                     # Lean file for the kernel check, constant 153/10000

`BAL` is k^3/N0, where N0 = 200 is the number from which the smaller error term holds. `loese` starts from random numbers. It stops when all inequalities hold and writes intermediate results. `runden.py` can be used at any time: it computes a valid certificate from every intermediate result, only the constant is smaller. A further argument of `loese` is a start vector, for example an earlier output, also for another number of pages. `start.py` makes a start vector from a Lean file with a finished certificate:

    python3 start.py Data4.lean start5.bin 5
    BAL=0.625 ZEIT=1800 ./loese k44.bin 32 5 0.934 100000 s5.bin start5.bin

Every run gives slightly different integers. Each result that passes the check is a valid certificate.

| k | target of the numerical solution, times 4k^2 | certificate (kB + 2E)/(2kA) | constant in the theorem |
|---|---|---|---|
| 4 | 0.9795 | 0.0153032 | 153/10000 = 0.0153 |
| 5 | 0.9342 | 0.0093403 | 467/50000 = 0.00934 |
| 6 | 0.8800 | 0.0061162 | 61/10000 = 0.0061 |
| 7 | 0.8290 | 0.0042280 | 211/50000 = 0.00422 |
| 8 | 0.7885 | 0.0030845 | 307/100000 = 0.00307 |

For k = 4 the target 0.985 is out of reach with these functions, even without the terms with E.

`aussagen.py` writes the file `Numbers.lean` with the final statements, the text for `Challenge.lean` and the file `Compare.lean` with the proof of the last statement:

    python3 aussagen.py "4:153/10000:103,5:467/50000:108,6:61/10000:115,7:211/50000:123,8:307/100000:131" 200 Numbers.lean Challenge_Zusatz.lean Compare.lean

`listen.py` writes `Lists.lean`, the list of the terms for each of the ten cyclic orders.

## Files

- `geometrie.py`: cyclic orders, flags, terms and symmetries, with the same numbering as in the Lean files
- `tafeln.py`: index tables for `loese.cpp`, for drawings of K_{p,q} and several kinds of roots
- `loese.cpp`: augmented Lagrangian method with factors of low rank. In every step it evaluates all inequalities and solves the Newton equation by conjugate gradients
- `runden.py`: rotates the functions so that their largest value becomes small, rounds to integers of 16 bits and computes the weights and constants for every cyclic order by a linear program
- `start.py`: start vector from a finished certificate
- `vorlage.py`, `aussagen.py`, `listen.py`: write the Lean files other than the data
- `pruefe_eine_seite.py`: independent check
