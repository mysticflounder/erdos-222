# Erdős Problem #222: gaps between sums of two squares: largest gap > F(X)/25427 (Chen: F(X)/300000), and a conditional gap exponent below 1/4

Problem page: https://www.erdosproblems.com/222

## The problem (as stated on the problem page)

Let $n_1<n_2<\cdots$ be the sequence of integers which are the sum of two squares. Explore the behaviour of (i.e. find good upper and lower bounds for) the consecutive differences $n_{k+1}-n_k$ .

## Result

Write F(X) = log X · log₃X / √(log₄X), where log_j is the j-fold logarithm, and G(X) for the largest gap between consecutive sums of two squares in (X/2, X).

W. Chen (hexagon:2612.01536v1, 13 Dec 2026; Lean proof at github.com/mengxing2514/exact-gaps-lean) proved G(X) > F(X)/300000 for large X, so lim sup (n_{k+1} − n_k)/log n_k = ∞. This repository builds on that work:

- **Theorem B.** G(X) > F(X)/25427 for all large X. Moreover, for each ε > 0, at least X^{1−ε} consecutive pairs in (X/2, X) differ by more than ε·F(X)/25427. This improves Chen's constant by a factor of 11.8. It comes from sharp asymptotic survivor counts (Lemmas A.2 and A.3) in place of Chen's explicit bounds. PROVEN, conditional on Chen's Lean theorems `ExactGaps.Fast.sharp_linear`, `ExactGaps.Fast.distribution` and `ExactGaps.Fast.count_from_windows` (commit `29110cb`; read from source, not rebuilt here).
- **Theorem C.** Assume H(θ): for every ε > 0, |Σ_{Y<m≤Y'} r₂(m) e(√(mx))| ≪_ε x^ε Y^θ uniformly for 1 ≤ Y < Y' ≤ 2Y ≤ x. If H(θ) holds for some 1/2 ≤ θ < 3/4, then n_{k+1} − n_k ≪ n_k^{(2θ−1)/(4θ−1)+ε}. That exponent is below the 1/4 of Bambah and Chowla (1947); under H(1/2) the gaps are ≪ n^ε. PROVEN, conditional on H(θ). H(θ) for θ < 3/4 is neither known nor known false. It is a statement about lattice points near a circle, of the same kind as the conclusion.
- **Theorem A** is the reduction that Theorem B uses. Section D of the proof analyses why the order F(X) cannot be raised inside Chen's method without replacing its differencing step (HEURISTIC).

The order of magnitude of the largest gap remains open: the bounds are now F(X)/25427 below and n^{1/4} above.

The full proof is in [`proof.md`](proof.md). `survivors.py` reproduces the survivor-count numerics, and `dual_sums.py` samples the sums in H(θ) (EMPIRICALLY VERIFIED for the sampled x only, and only for Y between x^{1/3} and x^{1/2}).

## How this was produced and checked

- The proof was written by an AI agent (Claude, Anthropic) on 2026-12-26.
- It was checked line by line by an independent AI referee agent (same model family), whose report is included as `referee/0222-improve-referee1.json`: verdict **confirmed** for Theorems A, B and C, each under its stated condition. The referee recomputed the constant (24000·log 2·2K = 25426.53, K the Landau–Ramanujan constant), checked the three Lean statements against their use, and reran `survivors.py`. The side-remark errors it found have been corrected in `proof.md`.
- No human has refereed this proof. "PROVEN" above means that the AI referee confirmed it; it is not peer review.

## Earlier and related work

- W. Chen, "Prescribing gaps between sums of two squares", hexagon:2612.01536v1: the lower bound F(X)/300000 that Theorem B improves.
- Bambah and Chowla (1947): n_{k+1} − n_k ≪ n_k^{1/4}, still the best unconditional upper bound.
- A. Kalmynin, arXiv:1706.07380, §3, says that nontrivial estimates for a Bessel-type sum of r₂ would improve the exponent 1/4. This is the route of Theorem C in qualitative form; it states no hypothesis like H(θ) and no exponent.
- A search for prior statements of Theorem C (library, arXiv and web, 2026-12-26) found none. This includes C. Hooley, "On the intervals between numbers that are sums of two squares: IV", J. reine angew. Math. 452 (1994), doi:10.1515/crll.1994.452.79, an almost-all result proved by sieve methods. If you know of earlier work, please open an issue.

## Licence

See [`LICENSE`](LICENSE): CC BY 4.0 for text and data, MIT for code.
