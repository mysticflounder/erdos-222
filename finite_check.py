# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy", "sympy"]
# ///
"""Finite check of the covering of proof.md for one gap length k.

Builds the Dietmann-Elsholtz prime set (exact 'needed' rule, 2-adic modulus 2^ell),
the free primes Q in (4k/9, 4k/5), the vertex set V, a greedy rainbow matching of
pairs {r, r+q} subset V, and then verifies directly, for every j in [1, k], that
y + j is forced to be a non-sum of two squares by the congruences that define y:
  (a) j mod 2^ell in S_ell  (y = 0 mod 2^ell), or
  (b) some kept prime p has v_p(4j - 1) odd (y = -1/4 mod p^(beta+1)), or
  (c) j in a matched pair {r, r+q} (y = q - r mod q^2).
Reports the KK-normalised cost sum(log p) / k before and after the pairing.
No CRT number is built: conditions (a)-(c) are exactly the congruence facts that the
proof uses, and each implies that y + j has a prime = 3 mod 4 to an odd power (or is
2^a(4m+3)).
"""
import sys
import math
import numpy as np
from sympy import primerange


def blocked_mask(n_max, ell):
    j = np.arange(n_max + 1, dtype=np.int64)
    r = j % (1 << ell)
    B = np.zeros(n_max + 1, dtype=bool)
    for a in range(0, ell - 1):
        B |= (r % (1 << (a + 2))) == (3 << a)
    return B


def main(k, ell, seed=1):
    rng = np.random.default_rng(seed)
    blocked = blocked_mask(k, ell)           # blocked[j] for j in [0, k]
    primes = [p for p in primerange(3, 4 * k + 1) if p % 4 == 3]
    # For every j with j unblocked, list odd-valuation primes of 4j-1 (p = 3 mod 4).
    # Needed rule: p is kept iff some unblocked j has v_p(4j-1) odd.  (This is the
    # exact minimal set for the natural classes; it contains Dietmann-Elsholtz's
    # excluded sets in its complement.)
    keep = {}
    cover_count = np.zeros(k + 1, dtype=np.int64)
    for p in primes:
        # j with 4j = 1 mod p, i.e. j = (p+1)/4 * ... solve 4j - 1 = 0 mod p
        inv4 = pow(4, -1, p)
        j0 = inv4 % p
        if j0 == 0:
            j0 = p
        js = np.arange(j0, k + 1, p, dtype=np.int64)
        if js.size == 0:
            continue
        vals = 4 * js - 1
        v = np.zeros(js.size, dtype=np.int64)
        t = vals.copy()
        while True:
            m = (t % p) == 0
            if not m.any():
                break
            v[m] += 1
            t[m] //= p
        good = (v % 2 == 1) & ~blocked[js]
        if good.any():
            keep[p] = True
            cover_count[js[good]] += 1
    # sanity: every unblocked j in [1,k] is covered
    unb = ~blocked
    unb[0] = False
    assert (cover_count[unb] > 0).all(), "natural covering failed"
    cost0 = sum(math.log(p) for p in keep)
    # vertex set V: j in (k/5, k], 4j-1 prime kept, 4j-1 > 4k/5, unblocked, covered only once
    isprime = np.zeros(4 * k + 1, dtype=bool)
    isprime[np.array(primes)] = True
    j = np.arange(k + 1)
    V = (~blocked) & (4 * j - 1 > 4 * k / 5) & isprime[np.clip(4 * j - 1, 0, 4 * k)]
    V[0] = False
    V &= cover_count == 1
    # free primes
    Q = [p for p in primes if 4 * k / 9 < p < 4 * k / 5 and p not in keep]
    rng.shuffle(Q)
    used = np.zeros(k + 1, dtype=bool)
    matched = []
    for q in Q:
        avail = V & ~used
        cand = np.nonzero(avail[1:k + 1 - q] & avail[1 + q:k + 1])[0] + 1
        if cand.size:
            r = int(cand[rng.integers(cand.size)])
            used[r] = used[r + q] = True
            matched.append((q, r))
    # modified prime set
    removed = set()
    for q, r in matched:
        removed.add(4 * r - 1)
        removed.add(4 * (r + q) - 1)
    cost1 = cost0 + sum(math.log(q) for q, _ in matched) - sum(math.log(p) for p in removed)
    # direct verification of covering for the modified construction
    ok = np.zeros(k + 1, dtype=bool)
    ok |= blocked
    for p in keep:
        if p in removed:
            continue
        inv4 = pow(4, -1, p)
        j0 = inv4 % p or p
        js = np.arange(j0, k + 1, p, dtype=np.int64)
        vals = 4 * js - 1
        v = np.zeros(js.size, dtype=np.int64)
        t = vals.copy()
        while True:
            m = (t % p) == 0
            if not m.any():
                break
            v[m] += 1
            t[m] //= p
        ok[js[v % 2 == 1]] = True
    for q, r in matched:
        # y = q - r mod q^2: y + r = q, y + r + q = 2q mod q^2; v_q = 1 for j = r + i q, q not | (1+i)
        for jj in range(r % q or q, k + 1, q):
            i = (jj - r) // q
            if (1 + i) % q != 0:
                ok[jj] = True
    ok[0] = True
    bad = np.nonzero(~ok)[0]
    print(f"k={k} ell={ell}: kept primes {len(keep)}, |V|={int(V.sum())}, |Q|={len(Q)}, "
          f"matched={len(matched)}, uncovered={bad.size}")
    print(f"  cost0/k={cost0/k:.5f} (1/cost0 = {k/cost0:.5f})  cost1/k={cost1/k:.5f} "
          f"(1/cost1 = {k/cost1:.5f})  saving/k={(cost0-cost1)/k:.5f}  "
          f"matched*log(k)/k={len(matched)*math.log(k)/k:.5f}")


if __name__ == "__main__":
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
    ell = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    main(k, ell)
