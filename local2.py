# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy"]
# ///
"""2-adic local data for the free-prime pairing (see proof.md, Section 4).

Residues mod 2^(L+2):
  A  = { x = 3 mod 4 : ((x+1)/4 mod 2^L) in S_L }   (prime x is not needed when 4j-1 = x)
  R1 = { x = 3 mod 4 : x not in A }                 (prime x is needed, j = (x+1)/4 unblocked)
  RQ = { x in A : 5x mod 2^(L+2) in A }             (prime x in (4Y/9, 4Y/5] not needed)
We count pairs (x, y) mod 2^(L+2), x in R1, y in RQ, x + 4y in R1, and report
  P = #{(x,y)} / 4^(L+2)    (probability for uniform x, y mod 2^(L+2))
  beta2 = 2^3 * P           (the 2-adic factor of the Hardy-Littlewood constant
                             for the three forms y, x, x + 4y).
"""
import sys
import numpy as np


def blocked_table(L):
    N = 1 << L
    x = np.arange(N, dtype=np.int64)
    B = np.zeros(N, dtype=bool)
    for a in range(0, L - 1):
        B |= (x % (1 << (a + 2))) == (3 << a)
    return B


def main(L):
    N = 1 << L
    M = 1 << (L + 2)
    B = blocked_table(L)
    x = np.arange(M, dtype=np.int64)
    three = (x % 4) == 3
    inA = np.zeros(M, dtype=bool)
    inA[three] = B[((x[three] + 1) // 4) % N]
    R1 = three & ~inA
    five = (5 * x) % M
    RQ = inA & inA[five]
    xs = np.nonzero(R1)[0]
    ys = np.nonzero(RQ)[0]
    count = 0
    for y in ys:
        count += int(R1[(xs + 4 * y) % M].sum())
    P = count / (M * M)
    print(f"L={L}: |R1|/M={R1.sum()/M:.6f} |RQ|/M={RQ.sum()/M:.6f} "
          f"pairs={count} P={P:.8f} beta2={8*P:.6f} "
          f"cond. prob x+4y in R1 = {count/(len(xs)*len(ys)):.6f}")


if __name__ == "__main__":
    for L in [int(a) for a in sys.argv[1:]] or [8, 10]:
        main(L)
