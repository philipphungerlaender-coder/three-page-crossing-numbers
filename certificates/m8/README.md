# Certificate for m = 8 (directory `m8`)

These programs were used to find the integer functions in `BookCrossing/K8/Data.lean` and the data in `BookCrossing/K8/Exact`. They are not needed for checking anything: the Lean kernel verifies the data without any assumption about their origin. The programs are research code with German comments. NumPy, SciPy and python-flint are needed, for the directory `genau` also SCS.

## Independent check

    python3 pruefe_k8.py ../../BookCrossing/K8        # directory with Data.lean, in the ZIP archive ../../lean/BookCrossing/K8

`pruefe_k8.py` does not use any of the other programs. It reads the Lean files, recomputes the numbers of crossings from the positions of the vertices and tests the inequality for all pairs of types in exact integers. It also checks that there are twelve optimal types up to symmetry and that the short list in `Short.lean` is complete (15 seconds, only NumPy).

    python3 genau/pruefe_genau.py ../../BookCrossing/K8

`genau/pruefe_genau.py` tests the finite computations behind the exact value for large n in the same way (10 seconds, only NumPy): the short list, the smaller list of 145 types, the 27 quadratic forms and the search through all lists of up to 8 types with small cost. It reads `Data.lean`, `Short.lean` and `Exact/*.lean`.

`zeichnung8.py` builds the drawings with 1, 3 or 2 crossings less than the general construction for n = 4 to 40 and counts their crossings by the definition.

## The inequality

For all types s, t

    M W(s,t) (3 C(s,t) - 7)  >=  sum of squares,    W(s,t) = w(s) + w(t) - sum_k g_k(s) g_k(t)  >=  1.

The factor W is allowed because of the optimality conditions of first order (weights w) and second order (functions g_k). The bound 7/3 is attained, so the inequality is an equality at many pairs, and the squares have to vanish on all optimal solutions. These conditions are solved exactly, and only the rest is rounded.

## Exact part (directory `exakt`)

    g++ -O3 -march=native -fopenmp -shared -fPIC pruef8.cpp -o pruef8.so
    (in the directory `numerik`: g++ -O3 -march=native -fopenmp -shared -fPIC sep.cpp -o sep.so)

    gram1.py, gram2.py              # the 2592 optimal triples of types, 144 classes of types, 48 triples of classes (drei8.npy: one triple for every orbit)
    erzw.py                         # pairs of types with equality (abschluss8.npz: orbits of such pairs, from abschluss2.py and abschluss3.py)
    elim.py, wgitter.py             # exact elimination: conditions on the weights, reduced basis of the lattice of solutions
    WEG=1e-3 bau8.py numerisch.npz zert.pkl 32 7 6    # numerical solution -> integer certificate (3 seconds)
    pruef8.py zert.pkl              # exact check of all pairs in 64-bit integers (3 seconds), prints GILT
    stich8.py zert.pkl              # random pairs with integers of arbitrary size
    lean8.py zert.pkl K8            # Data.lean

`geo8.py`, `funk8.py` and `ganz8.py` are used by these programs. The file `zertifikat.pkl` is the certificate in the Lean file. A new run can give slightly different functions, because the numerical bases depend on the linear algebra library.

## Numerical part (directory `numerik`)

    for f in sep sepg sepu sepw; do g++ -O3 -march=native -fopenmp -shared -fPIC $f.cpp -o $f.so; done
    g++ -O3 -march=native -shared -fPIC hess.cpp -o hess.so

`rel.py` contains the types, the costs, the symmetries and the spaces of functions. `maxlam.py` and `alm.py` search for the largest bound without weights, `wlam.py` and `sqp.py` with weights, `exaktw.py`, `sqpw.py`, `sqpu.py` and `sqpd.py` with the exact value 7/3 and the equalities. The last step is `sqpg.py`, which also uses the condition of second order. It maximizes the least distance t to the bound at all other pairs (the final solution has t = 7e-5), and it works with matrices of low rank and solves a quadratic program in every step. `projiz.py` makes the equalities exact up to rounding errors before `bau8.py`. The file `exakt/numerisch.npz` is the solution that was used. Finding it took several runs, each of which started from the result of the previous one, about eight hours in total on two processor cores.

## Exact value for large n (directory `genau`)

In a long list of types with the least number of crossings there is an optimal type that has distance 0 (equality in the inequality above) to all types of the list. So all types lie in a short list. For this list the least number of crossings is found by induction on n.

    python3 liste.py ../../../BookCrossing/K8     # the 249 types with distance 0 to one of twelve optimal types (5 seconds)
    python3 falten.py                             # 145 types remain without dominated types; three products of types that can be removed together
    python3 sdp27.py                              # 27 semidefinite programs, one for every choice of a missing factor (SCS, about 20 seconds each)
    python3 runde27.py                            # integer vectors, zert27.json
    g++ -O3 -march=native -o gew8 gew8.cpp
    python3 lean_genau.py K8                      # Short, Near*, Diag_*, Exact/*

The files `liste.npz`, `gefaltet.npz`, `produkte.json` and `zert27.json` are the ones that were used. With them `lean_genau.py` writes exactly the Lean files of the project.
