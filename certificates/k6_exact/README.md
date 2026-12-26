# Data for the exact value of the 3-page crossing number of K_{6,n}

`python3 generate.py` creates four parts of the formal proof in `BookCrossing/K6/Exact`: `Tab.lean`, `LV.lean`, `Parts.lean` and the files in `Run/`. It needs `numpy` and `g++` and takes about ten seconds. The result is the same on every run.

| File | Content |
|---|---|
| `types6.py` | the 4374 types, their costs (counted from the definition of a crossing), the 72 symmetries and the 70 orbits |
| `search.cpp` | both searches with the same rules and in the same order as in `BookCrossing/K6/Exact/Search.lean`; writes the 339 sets with energy -1 and an estimate of the running time of the kernel |
| `generate.py` | runs both programs, divides the searches into parts of a few seconds and writes the Lean files |

Nothing in these programs has to be trusted. The generated files contain only a list of 339 sets, a table for the positions of powers of two, the ranks of the orbits and the ranges into which the searches are divided. The Lean kernel repeats both searches itself.

Output of the search program:

```
first search:  104751 sets, 502465 steps, largest set 11, 339 sets with energy -1
second search: 130934 sets, 291486 steps, largest set 21
largest digit: 110
```
