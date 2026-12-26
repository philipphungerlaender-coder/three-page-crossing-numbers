# Certificate for all m and n (directory `mn`)

The certificate consists of the integer functions in `BookCrossing/Flag/Data.lean`. The programs in `programme` were used to find it. They are not needed for checking anything: the Lean kernel verifies the data without any assumption about their origin. The programs are research code with German comments. NumPy, SciPy and python-flint are needed.

## Independent check

    python3 pruefe_mn.py ../../BookCrossing/Flag/Data.lean        # in the ZIP archive ../../lean/BookCrossing/Flag/Data.lean

`pruefe_mn.py` does not use any of the other programs. It reads the Lean file, recomputes all 5 · 3¹² cases of the inequality from the definitions in exact integers and prints the resulting bound (less than half a minute, only NumPy).

## How the certificate was found

The drawings of de Klerk, Pasechnik and Salazar attain the constant 1/36 in the limit. Therefore 1461 of the 222 164 drawings of K_{3,4} (up to symmetry) have to satisfy the inequality with equality, and the quadratic forms have to vanish on certain vectors. The certificate satisfies these equations exactly, and all other inequalities with some slack.

    for f in sp schur; do g++ -O3 -march=native -fopenmp -shared -fPIC $f.cpp -o $f.so; done
    g++ -O3 -march=native -shared -fPIC abstieg.cpp -o abstieg.so

    bau.py                              # drawings of K_{3,4} up to symmetry and the matrices of the semidefinite program (b34.pkl, m34.npz)
    objekt.py                           # the drawings of K_{3,4} that are contained in the general construction
    seite2.py, seite3.py                # the 1461 drawings with equality (T1.npy) and the vectors on which the forms vanish (U3.pkl)
    gitter.py, gitter2.py               # integer basis of the remaining space (gitter.pkl)
    funktionale.py T1.npy gitter.pkl    # the 1461 equations in this basis (funktionale.pkl)
    schaelen.py, pivot5.py, endphase2.py          # exact elimination in integers, used by exakt.py
    kappa.py                            # the term with 3 η − 1 for all drawings (g324.npy)
    basisvek.py 150001 60000000 basis.npy         # contribution of some fixed squares
    rechte_seite.py 0.15                # right-hand side for κ = 3/20 (rhs.npy)
    SIG=0 DELTA=1e-2 GEW=10 BASIS=rhs.npy nlp5.py 1/9 5e-4 40 16,40,100 numerisch.npz start.npz     # Newton method for matrices of low rank, about 8 minutes
    runden3k.py numerisch.npz 54000000 135001 r.pkl 3 40 450000       # rounding: A = 54 000 000, E = 450 000
    zertifikatk.py r.pkl 135001 z.pkl   # further rows, so that all 1461 equations hold exactly, and check of all cases
    tab_exakt.py z.pkl tab.pkl
    schreibe_data.py tab.pkl ../../BookCrossing/Flag                  # Data.lean
    tab_lean2.py ../../BookCrossing/Flag                              # files with the tables of products
    steps_lean.py ../../BookCrossing/Flag                             # Steps.lean: short ways to rearrange the digits of the tables

The file `numerisch.npz` is the numerical solution that was used. The steps after it take less than a minute and give `Data.lean` character for character. The starting point `start.npz` for `nlp5.py` was an earlier solution without the term with κ.
