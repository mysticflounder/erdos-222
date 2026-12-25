# /// script
# requires-python = ">=3.11"
# dependencies = ["sympy"]
# ///
"""Referee (proof1): build the modified construction of proof.md Sections 3-4 literally
(range rules of Section 3, V and Q of Section 4, a greedy disjoint choice of e_q),
solve the congruence system by CRT, and certify for every 1 <= j <= k that y + j is
not a sum of two squares:
  * v_2(y+j) = a <= l-2 and (y+j)/2^a = 3 mod 4, read off (y+j) mod 2^l; or
  * some modulus prime p (= 3 mod 4) with v_p((y+j) mod p^e) odd and < e, where p^e || P.
Also checks log P1 <= log P0 - 2|M*| log(4k/5) and that P1 has no prime factor = 1 mod 4.
Usage: uv run --script ref1_construct.py k l [crt]
"""
import sys
import math
from sympy import primerange
from sympy.ntheory.modular import crt


def in_S(n, L):
    r = n % (1 << L)
    if r == 0:
        return False
    a = (r & -r).bit_length() - 1
    return a <= L - 2 and ((r >> a) % 4) == 3


MUTATE = False


def run(k, L, do_crt):
    M = 1 << (L + 2)
    inA = lambda x: x % 4 == 3 and in_S((x + 1) // 4, L)
    inRQ = lambda x: inA(x) and inA(5 * x % M)
    inR9 = lambda x: inRQ(x) and inA(9 * x % M)
    inR1 = lambda x: x % 4 == 3 and not inA(x)
    P3 = [p for p in primerange(3, 4 * k + 1) if p % 4 == 3]
    kept = []
    for p in P3:
        if 13 * p <= 4 * k:
            kept.append(p)
        elif 9 * p <= 4 * k:
            if not inR9(p % M):
                kept.append(p)
        elif 5 * p <= 4 * k:
            if not inRQ(p % M):
                kept.append(p)
        else:
            if not inA(p % M):
                kept.append(p)
    keptset = set(kept)
    beta = {p: int(math.floor(math.log(4 * k) / math.log(p) + 1e-12)) for p in P3}
    for p in P3:  # exact beta = max{b : p^b <= 4k}
        b = 0
        while p ** (b + 1) <= 4 * k:
            b += 1
        beta[p] = b
    Q = [q for q in P3 if 9 * q > 4 * k and 5 * q <= 4 * k and inRQ(q % M)]
    assert not (set(Q) & keptset)
    V = set(r for r in range(1, k + 1)
            if (4 * r - 1) in keptset and 5 * (4 * r - 1) > 4 * k and inR1((4 * r - 1) % M))
    used = set()
    match = []
    for q in Q:
        for r in sorted(V):
            if r + q in V and r not in used and r + q not in used:
                used.add(r)
                used.add(r + q)
                match.append((q, r))
                break
    removed = set()
    for q, r in match:
        removed.add(4 * r - 1)
        removed.add(4 * (r + q) - 1)
    assert len(removed) == 2 * len(match)
    mods, res = [1 << L], [0]
    expo = {}
    for p in kept:
        if p in removed:
            continue
        e = beta[p] + 1
        expo[p] = e
        pe = p ** e
        mods.append(pe)
        res.append((-pow(4, -1, pe)) % pe)
    for q, r in match:
        if MUTATE:
            continue
        expo[q] = 2
        mods.append(q * q)
        res.append((q - r) % (q * q))
    logP0 = L * math.log(2) + sum((beta[p] + 1) * math.log(p) for p in kept)
    logP1 = sum(math.log(m) for m in mods)
    bound = logP0 - 2 * len(match) * math.log(4 * k / 5)
    # residues of y modulo each prime power, without CRT
    ymod = {p: res[i + 1] for i, p in enumerate([p for p in kept if p not in removed])}
    for q, r in ([] if MUTATE else match):
        ymod[q] = (q - r) % (q * q)
    if do_crt:
        y, Pm = crt(mods, res)
        y = int(y) or int(Pm)
        for p, e in expo.items():
            assert y % (p ** e) == ymod[p] % (p ** e)
        assert y % (1 << L) == 0
    bad = []
    for j in range(1, k + 1):
        if do_crt:
            n2 = (y + j) % (1 << L)
        else:
            n2 = j % (1 << L)
        if n2 != 0:
            a = (n2 & -n2).bit_length() - 1
            if a <= L - 2 and ((n2 >> a) % 4) == 3:
                continue
        ok = False
        # primes p with p | y + j: p | (y+j) mod p  -> only check primes dividing 4j-1 or matched q
        cands = [p for p in expo if (ymod[p] + j) % p == 0]
        for p in cands:
            e = expo[p]
            t = ((y + j) if do_crt else (ymod[p] + j)) % (p ** e)
            if t == 0:
                continue
            v = 0
            while t % p == 0:
                t //= p
                v += 1
            if v % 2 == 1:
                ok = True
                break
        if not ok:
            bad.append(j)
    assert all(p % 4 == 3 for p in expo)
    print(f"k={k} L={L} kept={len(kept)} |Q|={len(Q)} |V|={len(V)} matched={len(match)} "
          f"uncertified j: {len(bad)} {bad[:10]}  logP1={logP1:.2f} <= bound {bound:.2f}: "
          f"{logP1 <= bound + 1e-9}  crt={'yes' if do_crt else 'no'}")
    return len(bad)


if __name__ == "__main__":
    k = int(sys.argv[1])
    L = int(sys.argv[2])
    do_crt = len(sys.argv) > 3 and sys.argv[3] == "crt"
    MUTATE = len(sys.argv) > 4 and sys.argv[4] == "mutate"
    run(k, L, do_crt)
