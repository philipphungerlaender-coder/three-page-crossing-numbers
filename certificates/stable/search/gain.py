"""The numbers U(m, n), g^(i)_{k,l}(m, n) and g(m, n) of Theorem 2 of the paper. Call: python3 gain.py m,n m,n ..."""
import sys


def U(m, n):
    return (m - 1) * (m - 2) // 6 * ((n - 1) * (n - 2) // 6)


def kappa(j, k):
    return k * (k - 1) // 2 if j == 0 else max(k - j, 0) ** 2 // 4


def sizes(n, i):
    """n_0, n_1, n_2 and t"""
    n0 = n // 3 - i; n1 = (n - n0) // 2; n2 = n - n0 - n1
    return n0, n1, n2, sum(x * (x - 1) // 2 for x in (n0, n1, n2)) - (n - 1) * (n - 2) // 6


def saving(m, n, i, k, l):
    """g^(i)_{k,l}(m, n) for m = 1 (mod 3)"""
    a = m // 3; n0, n1, n2, t = sizes(n, i); j, h = n2 - n0, n1 - n0
    return (k + l) * n0 - a * (k * (k - j) + l * (l - h)) - k * l + max(kappa(j, k), kappa(h, l)) - (a * a + a - 1) * t


def corner(m, n, k, l):
    """g^(0)_{k,l}(m, n) for m = 1 (mod 3)"""
    return saving(m, n, 0, k, l)


def best(m, n):
    """the largest number g^(i)_{k,l}(m, n) with i, k and l, for m = 1 (mod 3) and m <= n"""
    a = m // 3; r = max((saving(m, n, 0, k, l), 0, k, l) for k in range(a + 1) for l in range(a + 1))
    for i in (1, 2):
        n0, n1, n2, _ = sizes(n, i)  # larger k and l are not better, see Section 3 of the paper
        if n0 >= 0: r = max(r, max((saving(m, n, i, k, l), i, k, l) for k in range(n2 + 1) for l in range(n1 + 1)))
    return r


def gain(m, n):
    """g(m, n); the smaller number comes first"""
    m, n = min(m, n), max(m, n)
    if m % 3 == 1: return best(m, n)[0]
    return 2 * (m // 3) - 1 if m % 3 == 2 and n % 3 == 1 else 0


if __name__ == "__main__":
    for z in sys.argv[1:]:
        m, n = map(int, z.split(",")); print(f"K_{{{m},{n}}}: U = {U(m, n)}, g = {gain(m, n)}, U - g = {U(m, n) - gain(m, n)}")
