# Certificate for all m and n (directory `mn`)

The certificate consists of the integer functions in `BookCrossing/Flag/Data.lean`. The programs in `programs` were used to find it. They are not needed for checking anything: the Lean kernel verifies the data without any assumption about their origin.

## Independent check

    python3 pruefe_mn.py ../../BookCrossing/Flag/Data.lean        # in the ZIP archive ../../lean/BookCrossing/Flag/Data.lean

`pruefe_mn.py` does not use any of the other programs. It reads the Lean file, recomputes all 5 · 3¹² cases of the inequality from the definitions in exact integers and prints the resulting bound (less than half a minute, only NumPy).

## How the certificate was found

Every drawing of K_{3,4} has to satisfy an inequality between its number of crossings and some quadratic forms (Section 4 of the paper). The drawings of de Klerk, Pasechnik and Salazar attain the constant 1/36 in the limit. Therefore 1461 of the 222 164 drawings of K_{3,4} (up to symmetry) have to satisfy the inequality with equality, and the quadratic forms have to vanish on certain vectors. The certificate satisfies these equations exactly, and all other inequalities with some slack.

The programs need NumPy, SciPy and python-flint, and two small C++ libraries:

    cd programs
    g++ -O3 -march=native -fopenmp -shared -fPIC lowrank.cpp -o lowrank.so
    g++ -O3 -march=native -shared -fPIC descent.cpp -o descent.so

Run them in an empty working directory, where every program writes its results (about 0.5 GB). In the table, `programs`, `start.npz` and `numerical.npz` stand for the paths to this directory. The times are for two cores.

| Command | Result | Time |
|---|---|---|
| `python3 programs/drawings.py` | drawings of K_{3,4} up to symmetry, matrices of the semidefinite program | 40 s |
| `python3 programs/sharp.py` | the 1461 drawings with equality, integer bases of the spaces that remain for the quadratic forms | 5 s |
| `python3 programs/equations.py` | the 1461 equations in these bases, prepared for exact solutions in integers | 30 s |
| `python3 programs/solve.py new.npz --start start.npz` | numerical solution of low rank for κ = 3/20 | 4 min |
| `python3 programs/rounding.py numerical.npz certificate.pkl` | rounding (A = 54 000 000, E = 450 000), exact correction, check of all 222 164 inequalities | 25 s |
| `python3 programs/write_lean.py certificate.pkl DIRECTORY` | `Data.lean`, `TabA.lean` to `TabE.lean`, `Tables.lean` | 2 s |
| `python3 programs/steps.py DIRECTORY` | `Steps.lean`: short ways to rearrange the digits of the tables | 80 s |

The file `numerical.npz` is the numerical solution that was used. With it, the last three programs give the eight files in `BookCrossing/Flag` that contain data character for character. A new run of `solve.py` gives another solution (here called `new.npz`) and therefore another certificate, which is just as good: for the solution that we got from `start.npz` in a test, `rounding.py` and `pruefe_mn.py` confirmed all inequalities as well.

The file `start.npz` is an earlier solution of the same kind for κ = 0, in single precision. The first solution of low rank for κ = 0 was obtained from an interior point method for the whole semidefinite program, which has about 2.3 million unknowns (about one hour on two cores). This program is not included.
