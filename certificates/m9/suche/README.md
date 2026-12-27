# Search for the certificate for m = 9

Research code with German comments, NumPy and SciPy, two small C++ libraries (`sepw.cpp` needs a processor with AVX-512):

    g++ -O3 -march=native -fopenmp -shared -fPIC sep.cpp -o sep.so
    g++ -O3 -march=native -fopenmp -shared -fPIC sepw.cpp -o sepw.so
    g++ -O3 -march=native -shared -fPIC hess.cpp -o hess.so

- `typen9.py`: types, clusters, the lists of the types with 9, 10 and 11 crossings with a triple
- `sqpw.py`: numerical solution of low rank for the inequality for all pairs with two cluster terms and the two inequalities for the diagonal, for example
  `BOX=8 CAP=2 JJ=0,0.5 GG=3 NMIN=5 HART=1 RHO=200,200,10,1000,20000 python3 sqpw.py out.npz 600 loesung.npz 16 17 15`; `loesung.npz` is the solution that was used
- `runde9.py`: rounding and exact check, `python3 runde9.py loesung.npz zert.pkl 24 1 1 1`
- `nahform.py`: the quadratic form for lists with one or two types outside of `F0`, `python3 nahform.py runde nahform.npz nah.pkl 8 256`; `nahform.npz` is the numerical solution that was used (start with a larger rank and reduce it)
- `lean_daten.py`: Lean files `Data.lean`, `Opt.lean`, `Short.lean`, `Vectors.lean`, `python3 lean_daten.py zert.pkl nah.pkl directory`

With the two stored solutions the last three programs reproduce the four Lean files exactly (a few seconds). `nahform.py` and `lean_daten.py` read the table of the 65 types from `K9/Exact/Data1.lean`; if the Lean files are not in `../../../BookCrossing/K9`, set the environment variable `K9` to that directory. `abbildung.json` contains the index of the type by which each type of `F0` is replaced. The files in `K9/Exact` were created by `../kurz/kurz.py`.
