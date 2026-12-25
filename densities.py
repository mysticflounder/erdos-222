# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy"]
# ///
"""Exact unneeded-prime densities for the Richards / Dietmann-Elsholtz covering.

Setting (see proof.md).  y is chosen with y = a2 (mod 2^L) and 4y = -1 (mod p^{beta+1})
for the odd primes p = 3 (mod 4) that are kept.  For j in [1, Y] the integer y + j is
2-adically blocked when (a2 + j) mod 2^L lies in
    S_L = { 2^a b mod 2^L : a <= L-2, b = 3 (mod 4) }.
A prime p = 3 (mod 4) with p in (4Y/m_{i+1}, 4Y/m_i] is needed only for the j with
4j - 1 = m p, m an odd sum of two squares, m <= m_i.  The prime can be dropped when
every such j is 2-adically blocked.  That depends only on p mod 2^(L+2).

For each a2 and each threshold M we compute
    d(M) = #{ p mod 2^(L+2), p = 3 mod 4 : for all m in Sodd, m <= M,
               (a2 + (m p + 1)/4) mod 2^L in S_L } / #{p mod 2^(L+2), p = 3 mod 4}.
The construction then costs (with Kalmynin-Konyagin halving of large exponents)
    cost / Y = 2 * integral_0^1 (1 - d(M(u))) du,   M(u) = max{m in Sodd : m <= 1/u},
and gives limsup gap / log n >= Y / cost.
"""
import sys
from fractions import Fraction
import numpy as np


def odd_sums_two_squares(limit):
    out = []
    for m in range(1, limit + 1, 2):
        n, ok, p = m, True, 3
        while p * p <= n:
            if n % p == 0:
                e = 0
                while n % p == 0:
                    n //= p
                    e += 1
                if p % 4 == 3 and e % 2 == 1:
                    ok = False
                    break
            p += 2
        if ok and n > 1 and n % 4 == 3:
            ok = False
        if ok:
            out.append(m)
    return out


def blocked_table(L):
    """bool array B[x] for x in [0, 2^L): x in S_L (conservative: x = 0 not blocked)."""
    N = 1 << L
    x = np.arange(N, dtype=np.int64)
    B = np.zeros(N, dtype=bool)
    for a in range(0, L - 1):  # a <= L-2
        # x = 2^a * b with b odd, b = 3 mod 4 : x mod 2^(a+2) == 3*2^a
        B |= (x % (1 << (a + 2))) == (3 << a)
    return B


def densities(L, a2, ms):
    N = 1 << L
    M2 = 1 << (L + 2)
    B = blocked_table(L)
    p = np.arange(3, M2, 4, dtype=np.int64)  # residues = 3 mod 4 mod 2^(L+2)
    alive = np.ones(p.shape, dtype=bool)
    res = []
    for m in ms:
        j = ((m * p + 1) // 4) % N
        alive &= B[(a2 + j) % N]
        res.append(Fraction(int(alive.sum()), int(p.size)))
    return res


def cost(ms, d):
    """cost/Y = 2 * int_0^1 (1 - d(M(u))) du with breakpoints u = 1/m."""
    total = Fraction(0)
    for i, m in enumerate(ms):
        hi = Fraction(1, m)
        lo = Fraction(1, ms[i + 1]) if i + 1 < len(ms) else Fraction(0)
        total += (hi - lo) * (1 - d[i])
    return 2 * total


if __name__ == "__main__":
    L = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    mmax = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    a2s = [int(s) for s in sys.argv[3].split(",")] if len(sys.argv) > 3 else [0]
    ms = odd_sums_two_squares(mmax)
    for a2 in a2s:
        d = densities(L, a2, ms)
        # truncate: beyond last m, d assumed 0 (conservative: all primes kept)
        c = cost(ms, d)
        nz = [(m, str(x)) for m, x in zip(ms, d) if x > 0]
        print(f"L={L} a2={a2} cost/Y={float(c):.6f} const={float(1/c):.6f} "
              f"nonzero d: {nz[:8]}{' ...' if len(nz) > 8 else ''}")
