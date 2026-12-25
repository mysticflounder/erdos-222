# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy"]
# ///
"""Referee (proof1) independent recomputation of kappa_l, mu_l for proof.md.

Written independently of densities.py / pairing_constants.py:
  * S_l membership is decided from v_2 and the odd part directly;
  * the 2-adic probabilities are computed by histogram convolution, and for
    small l also by brute-force loops over all triples (cross-check);
  * the volumes are exact rationals computed by hand:
      V1 = (1/8)(64/45)^2, V2 = (1/12)(64/45)^3, V++ = V-- = (4/3)(16/45)^3, V+- = 0.
"""
import sys
from fractions import Fraction as F
import numpy as np


def in_S(n, L):
    r = n % (1 << L)
    if r == 0:
        return False
    a = (r & -r).bit_length() - 1
    return a <= L - 2 and ((r >> a) % 4) == 3


def sets(L):
    M = 1 << (L + 2)
    A = np.zeros(M, bool)
    for x in range(3, M, 4):
        A[x] = in_S((x + 1) // 4, L)
    three = np.zeros(M, bool)
    three[3::4] = True
    R1 = three & ~A
    x = np.arange(M)
    RQ = A & A[(5 * x) % M]
    R9 = RQ & A[(9 * x) % M]
    return M, A, R1, RQ, R9


def probs(L):
    M, A, R1, RQ, R9 = sets(L)
    r1 = R1.astype(np.int64)
    xs1 = np.nonzero(R1)[0]
    qs = np.nonzero(RQ)[0]
    # f+(x) = #{q in RQ : x+4q in R1}, f-(x) = #{q in RQ : x-4q in R1}
    # via histogram of 4q mod M
    h = np.bincount((4 * qs) % M, minlength=M)
    fp = np.zeros(M, np.int64)
    fm = np.zeros(M, np.int64)
    for s in np.nonzero(h)[0]:
        fp += h[s] * np.roll(r1, -s)   # r1[(x+s)%M]
        fm += h[s] * np.roll(r1, s)    # r1[(x-s)%M]
    # g(q) = #{x in R1 : x+4q in R1}
    g = np.array([int(r1[(xs1 + 4 * q) % M].sum()) for q in qs], np.int64)
    P1 = F(int((r1 * fp).sum()), M ** 2)
    P2 = F(int((g ** 2).sum()), M ** 3)
    Ppp = F(int((r1 * fp ** 2).sum()), M ** 3)
    Pmm = F(int((r1 * fm ** 2).sum()), M ** 3)
    Ppm = F(int((r1 * fp * fm).sum()), M ** 3)
    return M, A, R1, RQ, R9, P1, P2, Ppp, Ppm, Pmm


def brute(L):
    M, A, R1, RQ, R9 = sets(L)
    R1l = [x for x in range(M) if R1[x]]
    RQl = [q for q in range(M) if RQ[q]]
    c1 = c2 = cpp = cmm = cpm = 0
    for q in RQl:
        n = sum(1 for x in R1l if R1[(x + 4 * q) % M])
        c1 += n
        c2 += n * n
    for x in R1l:
        a = sum(1 for q in RQl if R1[(x + 4 * q) % M])
        b = sum(1 for q in RQl if R1[(x - 4 * q) % M])
        cpp += a * a
        cmm += b * b
        cpm += a * b
    return F(c1, M ** 2), F(c2, M ** 3), F(cpp, M ** 3), F(cpm, M ** 3), F(cmm, M ** 3)


V1 = F(1, 8) * F(64, 45) ** 2
V2 = F(1, 12) * F(64, 45) ** 3
Vpp = F(4, 3) * F(16, 45) ** 3
Vmm = Vpp
Vpm = F(0)


def report(L):
    M, A, R1, RQ, R9, P1, P2, Ppp, Ppm, Pmm = probs(L)
    n3 = M // 4
    dA = F(int(A.sum()), n3)
    dQ = F(int(RQ.sum()), n3)
    d9 = F(int(R9.sum()), n3)
    kappa = 2 * (F(1, 13) + (F(1, 9) - F(1, 13)) * (1 - d9)
                 + (F(1, 5) - F(1, 9)) * (1 - dQ) + F(4, 5) * (1 - dA))
    mu = 2 * P1 ** 2 * V1 ** 2 / (P2 * V2 + 2 * Ppp * Vpp + 4 * Ppm * Vpm + 2 * Pmm * Vmm)
    c = 1 / (kappa - mu)
    print(f"L={L} dA={dA} dQ={dQ} d9={d9} kappa={float(kappa):.6f} "
          f"P1={float(P1):.6e} P2={float(P2):.6e} P++={float(Ppp):.6e} P+-={float(Ppm):.6e} "
          f"P--={float(Pmm):.6e} mu={float(mu):.6f} c=1/(kappa-mu)={float(c):.6f}")
    return P1, P2, Ppp, Ppm, Pmm


if __name__ == "__main__":
    Ls = [int(a) for a in sys.argv[1:]] or [5, 6, 8, 10, 12]
    for L in Ls:
        t = report(L)
        if L <= 7:
            b = brute(L)
            print("   brute-force agrees:", tuple(t) == tuple(b))
    print(f"V1={float(V1):.6f} V2={float(V2):.6f} V++=V--={float(Vpp):.6f}  449/390={449/390:.6f}")
