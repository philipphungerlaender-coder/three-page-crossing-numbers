import numpy as np
def lbfgs(fun, x, it, m_=20):
    """einfaches L-BFGS mit Armijo-Suche; fun -> (f, g)"""
    f, g = fun(x); S, Y, R = [], [], []; hist = [f]
    for k in range(it):
        q = g.copy(); al = []
        for a, b, r in zip(S[::-1], Y[::-1], R[::-1]): t = r * float(a @ q); al.append(t); q -= t * b
        if S: q *= float(S[-1] @ Y[-1]) / float(Y[-1] @ Y[-1])
        else: q *= 1e-3 / max(1e-12, float(np.abs(g).max()))
        for a, b, r, t in zip(S, Y, R, al[::-1]): q += (t - r * float(b @ q)) * a
        d = -q; gd = float(g @ d)
        if gd >= 0: d = -g; gd = -float(g @ g); S, Y, R = [], [], []
        t = 1.0; ok = False
        for _ in range(12):
            xn = x + t * d; fn, gn = fun(xn)
            if fn <= f + 1e-4 * t * gd: ok = True; break
            t *= 0.4
        if not ok: break
        a, b = xn - x, gn - g; ab = float(a @ b)
        if ab > 1e-12 * float(b @ b): S.append(a); Y.append(b); R.append(1 / ab); S, Y, R = S[-m_:], Y[-m_:], R[-m_:]
        x, f, g = xn, fn, gn; hist.append(f)
        if f == 0: break
    return x, hist
