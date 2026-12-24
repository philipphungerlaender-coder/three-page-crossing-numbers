"""Lean-Daten im Fn-Format: Funktion = (e, v, tab) mit tab[q][g] = Liste von 2^m Zahlen in [0, 2^(v+1)); q-unabhaengig, wenn tab nur eine Seite hat."""
def packen(x, w):
    r = 0
    for i, a in enumerate(x): assert 0 <= a < 2 ** w; r |= int(a) << (w * i)
    return r
def fn(e, v, tab):
    lit = [[packen(t, v + 1) for t in s] for s in tab]
    if len(lit) == 1: return f"⟨{e}, {v}, fun _ g => [{', '.join(map(hex, lit[0]))}].getD g 0⟩"
    return f"⟨{e}, {v}, fun q g => ([{', '.join('[' + ', '.join(map(hex, s)) + ']' for s in lit)}].getD q []).getD g 0⟩"
def liste(name, L): return f"def {name} : List Fn := [\n  " + ",\n  ".join(fn(*x) for x in L) + "]\n"
def ziffern(werte, w):
    """werte: Liste der Laenge 3^d, Index = sum f(i) 3^i"""
    return packen(werte, w)
