# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy"]
# ///
"""Referee (proof1): empirical test of the Lemma 5.1 main terms (von Mangoldt weighted).

For a given k and l, computes exactly
  W1 = sum_q log q * sum_{r in E_q} log x log(x+4q)                       vs  8 P1 C2 V1 k^2
  W2 = sum_q log q * (sum_{r in E_q} log x log(x+4q))^2                   vs 32 P2 C2^2 V2 k^3
  W++ = sum_{v in V} log x_v (sum_{q: v+q in V} log q log x_{v+q})^2      vs 32 P++ C2^2 V++ k^3
  W-- = same with v-q                                                    vs 32 P-- C2^2 V-- k^3
  W+- = cross term                                                       vs 0
plus the unweighted counts S1, S2, S3 against s_i k^a / log^b k.
The 2-adic probabilities are taken from ref1_constants.py (independent code).
"""
import sys
import math
import numpy as np
from ref1_constants import probs, V1, V2, Vpp, Vmm, in_S

C2 = 0.6601618158468695739


def sieve(n):
    s = np.ones(n + 1, bool)
    s[:2] = False
    for p in range(2, int(n ** 0.5) + 1):
        if s[p]:
            s[p * p::p] = False
    return s


def main(k, L):
    M, A, R1, RQ, R9, P1, P2, Ppp, Ppm, Pmm = probs(L)
    isp = sieve(4 * k)
    r = np.arange(k + 1)
    x = 4 * r - 1
    x[0] = 1
    inV = np.zeros(k + 1, bool)
    sel = (x > 4 * k / 5) & (x <= 4 * k)
    sel[0] = False
    inV[sel] = isp[x[sel]] & R1[x[sel] % M]
    wV = np.where(inV, np.log(np.maximum(x, 2)), 0.0)
    iV = inV.astype(np.float64)
    Q = [q for q in range(3, 4 * k // 5 + 1, 4) if isp[q] and 4 * k / 9 < q and RQ[q % M]]
    W1 = W2 = 0.0
    S1 = S2 = 0
    Dp = np.zeros(k + 1)
    Dm = np.zeros(k + 1)
    dp = np.zeros(k + 1)
    dm = np.zeros(k + 1)
    for q in Q:
        if q >= k:
            continue
        lq = math.log(q)
        prod = wV[1:k + 1 - q] * wV[1 + q:k + 1]
        e = float(prod.sum())
        W1 += lq * e
        W2 += lq * e * e
        cnt = int((inV[1:k + 1 - q] & inV[1 + q:k + 1]).sum())
        S1 += cnt
        S2 += cnt * cnt
        Dp[1:k + 1 - q] += lq * wV[1 + q:k + 1]
        Dm[1 + q:k + 1] += lq * wV[1:k + 1 - q]
        dp[1:k + 1 - q] += iV[1 + q:k + 1]
        dm[1 + q:k + 1] += iV[1:k + 1 - q]
    Wpp = float((wV * Dp ** 2).sum())
    Wmm = float((wV * Dm ** 2).sum())
    Wpm = float((wV * Dp * Dm).sum())
    S3 = float((iV * (dp + dm) ** 2).sum())
    pred1 = 8 * float(P1) * C2 * float(V1) * k ** 2
    pred2 = 32 * float(P2) * C2 ** 2 * float(V2) * k ** 3
    predpp = 32 * float(Ppp) * C2 ** 2 * float(Vpp) * k ** 3
    predmm = 32 * float(Pmm) * C2 ** 2 * float(Vmm) * k ** 3
    s1 = 8 * float(P1) * C2 * float(V1)
    s2 = 32 * float(P2) * C2 ** 2 * float(V2)
    s3 = 32 * C2 ** 2 * (float(Ppp) * float(Vpp) + float(Pmm) * float(Vmm))
    lk = math.log(k)
    print(f"k={k} L={L} |Q|={len(Q)} |V|={int(inV.sum())}")
    print(f"  W1/pred = {W1 / pred1:.4f}   W2/pred = {W2 / pred2:.4f}   "
          f"W++/pred = {Wpp / predpp:.4f}   W--/pred = {Wmm / predmm:.4f}   W+- = {Wpm}")
    print(f"  S1/(s1 k^2/log^3 k) = {S1 / (s1 * k**2 / lk**3):.4f}   "
          f"S2/(s2 k^3/log^5 k) = {S2 / (s2 * k**3 / lk**5):.4f}   "
          f"S3/(s3 k^3/log^5 k) = {S3 / (s3 * k**3 / lk**5):.4f}")


if __name__ == "__main__":
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 10 ** 6
    L = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    main(k, L)
