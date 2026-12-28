"""Independent checks for the proof of Theorem 8(c), without Lean, in exact arithmetic (a few seconds).
1. the function K and the inequality K(u) + 4K(e) >= 0, for all t up to 400
2. the polynomials alpha, beta, gamma, P0, P1, P2 (enough points for their degrees) and the signs of the coefficients
3. the sum of the two inequalities, for all k up to 40 and all N from 3k to 60k
4. random drawings of K_{N,N}: both inequalities, 6 Phi >= 5 S and the bound for N, crossings counted from the definition
5. the step from K_{n,n} to K_{m,n}, for random drawings, by counting all subgraphs
6. the drawing of de Klerk, Pasechnik and Salazar: the bound for all m, n <= 100 and the factors 2 and 3/2"""
import random, itertools
from fractions import Fraction as F
from math import comb
random.seed(2)

# 1
for t in range(1, 401):
    K = lambda d: 36*t*max(0, 3*t+1-d) - 5*(4*t+1-d)*(4*t-d)
    assert all(K(u) > 0 for u in range(0, 2*t+1))
    for d in range(0, 3*t+2): assert K(d) == 28*t*t + 16*t + (4*t+5)*d - 5*d*d
    for u in range(1, 2*t+1):
        for i in (-1, 0, 1):
            if 2*t <= 2*u+i <= 4*t: assert K(u) + 4*K(2*u+i) >= 0, (t, u, i)
    assert 4*K(3*t+1) == -20*t*(t-1)
print("1: K ok")

# 2
def binom(a, b):
    v = F(1)
    for i in range(b): v = v*(a-i)/(i+1)
    return v
def one(k, N, t):                                     # first inequality without S
    r = 4*t; return binom(r,2)*N*N - 2*k*N*binom(r+1,3) + 3*k*binom(r+2,4)
def two(k, N, t):                                     # second inequality without Phi
    p = 3*t; return p*p*(N*N - F(k,2)*(p+1)*(2*N-p-1))
def goal(k, N): return (F(1,6*k*k)+F(1,16*k**3))*N**4 - F(1,k)*N**3
def greek(t, x):
    return (128*t*t*x*x - 32*t*x*x - F(256,3)*t**3*x + F(16,3)*t*x, 32*t**4 + 16*t**3 - 2*t*t - t,
            144*t*t*x*x - 108*t**3*x - 36*t*t*x, F(9,2)*t*t*(3*t+1)**2,
            F(128,3)*x**4 - 64*x**3, 16*x**4)
def pol(coeffs, y, z):                                # coeffs[i][j]: coefficient of z^i y^j
    return sum(c*z**i*y**j for i, row in enumerate(coeffs) for j, c in enumerate(row))
P0 = [[F(15,2),100,96,-64,-F(128,3)], [38,F(832,3),32,-F(512,3)], [F(184,3),192,-128], [32]]
P1 = [[F(1803,16),2161,2418,-1648,-F(3056,3)], [776,F(18364,3),752,-F(12224,3)], [F(4276,3),4080,-3104], [788,-208]]
P2 = [[F(639,16),189,234,-176,-F(304,3)], [171,540,48,-F(1216,3)], [F(513,2),336,-320], [139,-F(136,3)], [F(67,6)]]
pts = [F(i) for i in range(-3, 4)]
for t in pts:
    for x in pts:
        a, a1, b, b1, g, g1 = greek(t, x)
        for k in range(1, 7):
            N = 4*k*x
            assert one(k, N, t) == k*(k*a+a1) and two(k, N, t) == k*(k*b+b1) and goal(k, N) == k*(k*g+g1)
for y in pts:
    for z in pts:
        a, a1, b, b1, g, g1 = greek(1+z, F(3,4)+y+z)
        assert pol(P0, y, z) == a-g and pol(P1, y, z) == 10*(a-g)+5*(a1-g1)+12*(b-g) and pol(P2, y, z) == 2*(b-g)+b1-g1
for P in (P0, P1, P2):
    for row in P:                                     # pair every negative term with a larger positive one of smaller degree
        free = [(j, c) for j, c in enumerate(row) if c > 0]
        for j, c in reversed([(j, c) for j, c in enumerate(row) if c < 0]):
            i, d = next((i, d) for i, d in free if i < j and d > -c); free.remove((i, d))
        assert row[0] > 0                             # so the sum is positive for 0 <= y <= 1
print("2: polynomials ok")

# 3
for k in range(2, 41):
    for N in range(3*k, 60*k+1):
        t = (N+k)//(4*k)
        assert F(N,4*k)-F(3,4) < t <= F(N,4*k)+F(1,4) and t >= 1 and 3*t < N and (4*t < N or N <= 6)
        r, p = 4*t, 3*t
        A = comb(r,2)*N*N - 2*k*N*comb(r+1,3) + 3*k*comb(r+2,4)
        B2 = p*p*(2*N*N - k*(p+1)*(2*N-p-1))
        assert (5*(k-2)*A + 6*B2)*48*k**3 >= (5*k+2)*((8*k+3)*N**4 - 48*k*k*N**3), (k, N)
print("3: sum ok")

# 4
def crossings(edges):
    """edges: list of (x, y) with x < y on one page"""
    c = 0
    for i in range(len(edges)):
        a, b = edges[i]
        for j in range(i):
            u, v = edges[j]
            if len({a, b, u, v}) == 4 and ((a < u < b) != (a < v < b)): c += 1
    return c
def test(k, N, kind, page):
    M = 2*N; t = (N+k)//(4*k); r = 4*t; p = 3*t
    pages = [[] for _ in range(k)]
    for x in range(M):
        for y in range(x+1, M):
            if kind[x] != kind[y]: pages[page(x, y)].append((x, y))
    c = sum(crossings(e) for e in pages)
    S = Phi = 0
    pre = [0]
    for x in range(2*M): pre.append(pre[-1] + kind[x % M])
    for x in range(M):
        for d in range(1, M):
            if kind[x] != kind[(x+d) % M]:
                i = pre[x+d] - pre[x+1]; j = d-1-i
                Phi += max(0, p-i)*max(0, p-j)          # every side of every chord once
                if d < r: S += comb(r+1-d, 2)
    assert c >= one(k,N,t) - S and c >= two(k,N,t) + (F(k,2)-1)*Phi and 6*Phi >= 5*S and c >= goal(k,N), (k,N,c)
num = 0
for k, N, rep in ((2,7,60),(2,9,60),(2,14,20),(3,10,40),(3,13,30),(3,22,4),(4,14,20),(4,19,8),(5,17,10),(6,20,5)):
    for z in range(rep):
        L = random.choice([1,2,max(1,N//k),N//2,N])
        kind = [(x//L) % 2 for x in range(2*N)]
        if sum(kind) != N: kind = [x % 2 for x in range(2*N)]
        for _ in range(random.choice([0, 0, 2, N])):
            i, j = random.randrange(2*N), random.randrange(2*N); kind[i], kind[j] = kind[j], kind[i]
        if z % 3 == 0: pg = lambda x, y: random.randrange(k)
        else: pg = lambda x, y: ((x+y) % (2*N))*k//(2*N)          # parallel classes
        test(k, N, kind, pg); num += 1
print("4:", num, "drawings ok")

# 5
def drawing(m, n, k):
    pos = list(range(m+n)); random.shuffle(pos)
    return pos[:m], pos[m:], [[random.randrange(k) for _ in range(n)] for _ in range(m)]
def count(a, b, page, rows, k):
    return sum(crossings([(min(a[i],b[j]),max(a[i],b[j])) for i in rows for j in range(len(b)) if page[i][j]==h]) for h in range(k))
for m, n, k in ((4,2,2),(5,3,2),(6,3,2),(6,4,3),(7,3,2),(7,5,2),(8,3,2)):
    for _ in range(4):
        a, b, page = drawing(m, n, k)
        total = sum(count(a, b, page, rows, k) for rows in itertools.combinations(range(m), n))
        assert total == comb(m-2, n-2)*count(a, b, page, range(m), k)
        assert F(comb(m,n), comb(m-2,n-2)) == F(m*(m-1), n*(n-1)) >= F(m*m, n*n)
print("5: average ok")

# 6
def pairs(m, k): return sum(comb(m//k + (i < m%k), 2) for i in range(k))
def bound(m, n, k): return (F(1,6*k*k)+F(1,16*k**3))*m*m*n*n - F(m*n*max(m,n), k)
for k in range(2, 13):
    for m in range(1, 101):
        for n in range(m, 101):
            z = pairs(m,k)*pairs(n,k)
            assert z >= bound(m, n, k)
            assert 4*z == m//k*(m+m%k-k)*(n//k*(n+n%k-k))
    for l, f in ((24*k, F(2)), (16*k*k, F(3,2))):
        for m in (l, l+1, l+k-1, 2*l+1):
            for n in (m, m+1, 2*m, 5*m+3): assert pairs(m,k)*pairs(n,k) < f*bound(m, n, k), (m, n, k)
    for m in (6*k, 6*k+1, 9*k):
        for n in (m, 3*m): assert bound(m, n, k) > 0
print("6: drawing of de Klerk, Pasechnik and Salazar ok")
