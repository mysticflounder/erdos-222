"""Count the Richards survivors exactly and compare with 2*K*d*sqrt(log(4d/z))/log z.

S(z, d) = { 1 <= s < d : 4s-1 has no prime p <= z, p = 3 mod 4, with odd valuation }.
Proof claim: |S| = (1+o(1)) * 2K * d * sqrt(log(4d/z)) / log z  (d/z -> oo, d < z^2/4),
K = Landau-Ramanujan constant 0.764223653589...
Also prints the harmonic sum over odd sums of two squares, compared with K*sqrt(log V).
Usage: uv run python survivors.py
"""
import math
import sys

import numpy as np

K = 0.7642236535892206


def spf_sieve(n):
    spf = np.zeros(n + 1, dtype=np.int64)
    for p in range(2, n + 1):
        if spf[p] == 0:
            spf[p::p][spf[p::p] == 0] = p
    return spf


def odd_part_in_B(m, spf):
    """True if m odd and every prime 3 mod 4 divides m to even order."""
    if m % 2 == 0:
        return False
    while m > 1:
        p = spf[m]
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        if p % 4 == 3 and e % 2 == 1:
            return False
    return True


def survivors(z, d, spf):
    cnt = 0
    for s in range(1, d):
        m = 4 * s - 1
        ok = True
        while m > 1:
            p = spf[m]
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            if p <= z and p % 4 == 3 and e % 2 == 1:
                ok = False
                break
        if ok:
            cnt += 1
    return cnt


def main():
    N = 4 * 2_000_000
    spf = spf_sieve(N)
    print("harmonic sum over odd v in B, v <= V, vs K*sqrt(log V)")
    acc = 0.0
    marks = {10**j for j in range(1, 7)}
    for v in range(1, 10**6 + 1):
        if odd_part_in_B(v, spf):
            acc += 1.0 / v
        if v in marks:
            print(f"  V={v:>8}  sum={acc:.5f}  K*sqrt(logV)={K*math.sqrt(math.log(v)):.5f}  ratio={acc/(K*math.sqrt(math.log(v))):.4f}")
    print("survivor counts")
    for z, k in [(2000, 8), (2000, 64), (2000, 500), (20000, 16), (20000, 90), (100000, 20)]:
        d = k * z
        if 4 * d > N:
            continue
        S = survivors(z, d, spf)
        pred = 2 * K * d * math.sqrt(math.log(4 * k)) / math.log(z)
        print(f"  z={z:>6} k={k:>4} d={d:>8} |S|={S:>7} pred={pred:9.1f} ratio={S/pred:.3f}")
    sys.stdout.flush()


if __name__ == "__main__":
    main()
