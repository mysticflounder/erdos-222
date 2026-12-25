# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy", "scipy"]
# ///
"""Main-term constants for the free-prime pairing (proof.md, Sections 4-5).

Normalisation k = 1.  Variables: q = y in (a, b) (a free prime of the Dietmann-Elsholtz
construction), p = x in (4/5, 4] with x in R1, and x + 4y in R1, x + 4y <= 4.
  s1 = 2^3 P1 C2 V1                       (S1 = s1 k^2 / log^3 k)
  s2 = 2^5 P2 C2^2 V2                     (sum_q |E_q|^2 = s2 k^3 / log^5 k)
  s3 = 2^5 C2^2 (P++ V++ + 2 P+- V+- + P-- V--)   (sum_v deg(v)^2 = s3 k^3 / log^5 k)
  mu = s1^2 / (s2 + 2 s3)                 (rainbow matching of size >= mu k / log k)
  new constant = 390 / (449 - 390 mu)
The 2-adic probabilities P are computed exactly mod 2^(L+2) (conservative blocked set).
"""
import sys
import numpy as np
from scipy.integrate import quad

C2 = 0.66016181584686957  # twin prime constant prod_{p>2} (1 - 1/(p-1)^2)


def blocked_table(L):
    N = 1 << L
    x = np.arange(N, dtype=np.int64)
    B = np.zeros(N, dtype=bool)
    for a in range(0, L - 1):
        B |= (x % (1 << (a + 2))) == (3 << a)
    return B


def residue_sets(L):
    N = 1 << L
    M = 1 << (L + 2)
    B = blocked_table(L)
    x = np.arange(M, dtype=np.int64)
    three = (x % 4) == 3
    inA = np.zeros(M, dtype=bool)
    inA[three] = B[((x[three] + 1) // 4) % N]
    R1 = three & ~inA
    RQ = inA & inA[(5 * x) % M]
    return M, R1, RQ


def two_adic(L):
    M, R1, RQ = residue_sets(L)
    r1 = R1.astype(np.int64)
    rq = RQ.astype(np.int64)
    ys = np.nonzero(RQ)[0]
    xs = np.arange(M)
    fplus = np.zeros(M, dtype=np.int64)   # f+(x) = #{y in RQ : x + 4y in R1}
    fminus = np.zeros(M, dtype=np.int64)  # f-(x) = #{y in RQ : x - 4y in R1}
    for y in ys:
        fplus += r1[(xs + 4 * y) % M]
        fminus += r1[(xs - 4 * y) % M]
    g = np.zeros(M, dtype=np.int64)       # g(y) = #{x in R1 : x + 4y in R1}
    x1 = np.nonzero(R1)[0]
    for y in ys:
        g[y] = r1[(x1 + 4 * y) % M].sum()
    P1 = (r1 * fplus).sum() / M**2
    P2 = (rq * g**2).sum() / M**3
    Ppp = (r1 * fplus**2).sum() / M**3
    Pmm = (r1 * fminus**2).sum() / M**3
    Ppm = (r1 * fplus * fminus).sum() / M**3
    return P1, P2, Ppp, Ppm, Pmm


def volumes(a, b, xlo=0.8):
    V1 = quad(lambda u: max(0.0, 4 - 4 * u - xlo), a, b)[0]
    V2 = quad(lambda u: max(0.0, 4 - 4 * u - xlo) ** 2, a, b)[0]
    lp = lambda x: max(0.0, min(b, (4 - x) / 4) - a)
    lm = lambda x: max(0.0, min(b, (x - xlo) / 4) - a)
    pts = sorted({xlo, 4 - 4 * b, 4 - 4 * a, xlo + 4 * a, xlo + 4 * b, 4.0})
    pts = [p for p in pts if xlo <= p <= 4]
    Vpp = quad(lambda x: lp(x) ** 2, xlo, 4, points=pts, limit=200)[0]
    Vmm = quad(lambda x: lm(x) ** 2, xlo, 4, points=pts, limit=200)[0]
    Vpm = quad(lambda x: lp(x) * lm(x), xlo, 4, points=pts, limit=200)[0]
    return V1, V2, Vpp, Vpm, Vmm


def mu_for(tw, a, b, xlo=0.8):
    P1, P2, Ppp, Ppm, Pmm = tw
    V1, V2, Vpp, Vpm, Vmm = volumes(a, b, xlo)
    s1 = 8 * P1 * C2 * V1
    s2 = 32 * P2 * C2**2 * V2
    s3 = 32 * C2**2 * (Ppp * Vpp + 2 * Ppm * Vpm + Pmm * Vmm)
    mu = s1**2 / (s2 + 2 * s3)
    return mu, s1, s2, s3


if __name__ == "__main__":
    L = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    tw = two_adic(L)
    print("L =", L, "2-adic probabilities P1,P2,P++,P+-,P-- =", [f"{t:.6e}" for t in tw])
    best = None
    grid = np.linspace(4 / 9, 0.8, 41)
    for i, a in enumerate(grid):
        for b in grid[i + 1:]:
            mu = mu_for(tw, a, b)[0]
            if best is None or mu > best[0]:
                best = (mu, a, b)
    for (a, b) in [(4 / 9, 0.8), (best[1], best[2])]:
        mu, s1, s2, s3 = mu_for(tw, a, b)
        print(f"a={a:.4f} b={b:.4f} s1={s1:.6f} s2={s2:.6f} s3={s3:.6f} mu={mu:.6f} "
              f"const={390/(449-390*mu):.6f} (390/449={390/449:.6f})")
