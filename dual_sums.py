"""Empirical look at the hypothesis H(theta) of proof.md, Part C.

H(theta): |sum_{Y < m <= Y'} r(m) e(sqrt(m x))| << x^eps Y^theta,  Y < Y' <= 2Y,
in the range Y <= x^(1/2)  (r = r_2, e(t) = exp(2 pi i t)).

For each dyadic Y we sample x in [Y^2, Y^3] (random reals, and perfect squares t^2,
which make every term with m a perfect square equal to r(m)), take the maximum over
Y' of the partial sums, and report max / sqrt(Y) and max / Y^(3/4).
This tests sampled x only; it says nothing about the supremum over all x.
Usage: uv run --with numpy python dual_sums.py
"""
import math

import numpy as np

rng = np.random.default_rng(20261226)


def r2_table(n):
    # r(m) = 4 * sum_{d | m} chi_4(d)
    chi = np.zeros(n + 1, dtype=np.int64)
    idx = np.arange(n + 1)
    chi[idx % 4 == 1] = 1
    chi[idx % 4 == 3] = -1
    r = np.zeros(n + 1, dtype=np.int64)
    for d in range(1, n + 1):
        if chi[d] != 0:
            r[d::d] += chi[d]
    return 4 * r


def max_partial(Y, x, r):
    m = np.arange(Y + 1, 2 * Y + 1, dtype=np.float64)
    ph = np.sqrt(m * x)
    ph = ph - np.floor(ph)
    terms = r[Y + 1 : 2 * Y + 1] * np.exp(2j * math.pi * ph)
    return np.max(np.abs(np.cumsum(terms)))


def main():
    top = 2**15
    r = r2_table(2 * top + 1)
    print(f"{'Y':>6} {'kind':>7} {'n_x':>5} {'max/Y^.5':>9} {'max/Y^.75':>9} {'mean/Y^.5':>9}")
    for e in range(8, 16):
        Y = 2**e
        for kind in ("random", "square"):
            vals = []
            nx = 400
            for _ in range(nx):
                if kind == "random":
                    x = float(rng.uniform(Y**2, Y**3))
                else:
                    t = int(rng.integers(Y, int(Y**1.5)))
                    x = float(t) ** 2
                vals.append(max_partial(Y, x, r))
            vals = np.array(vals)
            print(f"{Y:>6} {kind:>7} {nx:>5} {vals.max()/Y**0.5:9.3f} {vals.max()/Y**0.75:9.3f} {vals.mean()/Y**0.5:9.3f}")


if __name__ == "__main__":
    main()
