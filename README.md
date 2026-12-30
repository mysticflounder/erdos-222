# Erdős problem 222: gaps between sums of two squares

Version 1.0.0, 30 December 2026. [doi:10.5281/zenodo.25800404](https://doi.org/10.5281/zenodo.25800404)

The largest gap between consecutive sums of two squares in (X/2, X) exceeds F(X)/25427 for all large X (Theorem B, Lean-checked, conditional on Landau's theorem). Under a hypothesis H(θ) on a dual exponential sum, the gaps are ≪ n^{(2θ−1)/(4θ−1)+ε}, an exponent below 1/4 (Theorem C).

Problem page: https://www.erdosproblems.com/222

## The problem (as stated on the problem page)

Let $n_1<n_2<\cdots$ be the sequence of integers which are the sum of two squares. Explore the behaviour of (i.e. find good upper and lower bounds for) the consecutive differences $n_{k+1}-n_k$ .

## Result

Write F(X) = log X · log₃X / √(log₄X), where log_j is the j-fold logarithm, and G(X) for the largest gap between consecutive sums of two squares in (X/2, X).

W. Chen (hexagon:2612.01536v1, 13 Dec 2026; Lean proof at github.com/mengxing2514/exact-gaps-lean) proved G(X) > F(X)/300000 for large X, so lim sup (n_{k+1} − n_k)/log n_k = ∞. This repository builds on that work:

- **Theorem B.** G(X) > F(X)/25427 for all large X. Moreover, for each 0 < ε ≤ 1 and all large X, at least X^{1−ε} consecutive pairs in (X/2, X) differ by more than ε·F(X)/25427. This improves Chen's constant by a factor of 11.8. It comes from sharp asymptotic survivor counts (Lemmas A.2 and A.3) in place of Chen's explicit bounds. PROVEN, and Lean-checked (see "Lean formalization"), with Chen's project rebuilt as a dependency and conditional only on Landau's theorem for sums of two squares. The informal proof uses Chen's Lean theorems `ExactGaps.Fast.sharp_linear`, `ExactGaps.Fast.distribution` and `ExactGaps.Fast.count_from_windows` (commit `29110cb`).
- **Theorem C.** Assume H(θ): for every ε > 0, |Σ_{Y<m≤Y'} r₂(m) e(√(mx))| ≪\_ε x^ε Y^θ uniformly for 1 ≤ Y < Y' ≤ 2Y ≤ x. If H(θ) holds for some 1/2 ≤ θ < 3/4, then n_{k+1} − n_k ≪ n_k^{(2θ−1)/(4θ−1)+ε}. That exponent is below the 1/4 of Bambah and Chowla (1947); under H(1/2) the gaps are ≪ n^ε. PROVEN, conditional on H(θ). H(θ) for θ < 3/4 is neither known nor known false. It is a statement about lattice points near a circle, of the same kind as the conclusion.
- **Theorem A** is the reduction that Theorem B uses. Section D of the proof analyses why the order F(X) cannot be raised inside Chen's method without replacing its differencing step (HEURISTIC).

The order of magnitude of the largest gap remains open: the bounds are now F(X)/25427 below and n^{1/4} above.

The full proof is in [`proof.md`](proof.md), and the [PDF](paper/erdos-222.pdf) is typeset from it by `scripts/build-pdf.sh`. `survivors.py` reproduces the survivor-count numerics, and `dual_sums.py` samples the sums in H(θ) (EMPIRICALLY VERIFIED for the sampled x only, and only for Y between x^{1/3} and x^{1/2}).

## How this was produced and checked

- The proof in `proof.md` was written by an AI agent (Claude Opus 5.5, Anthropic) on 26 December 2026. It builds on W. Chen's paper and Lean project.
- It was checked line by line by a separate AI referee agent (Claude Opus 5.5, Anthropic), whose report is included as `referee/0222-improve-referee1.json`: verdict **confirmed** for Theorems A, B and C, each under its stated condition. The referee recomputed the constant (24000·log 2·2K = 25426.53, K the Landau–Ramanujan constant), checked the three Lean statements against their use, and reran `survivors.py`. The side-remark errors it found have been corrected in `proof.md`.
- The Lean formalization was written by an AI agent (Claude Opus 5.5, Anthropic) on 26 December 2026.
- No human has refereed this proof. "PROVEN" above means that the AI referee confirmed it; it is not peer review.

## Earlier and related work

Searches on 26 and 30 December 2026 found no earlier statement of Theorem A with an explicit constant, of Theorem B or a better constant, of the sharp forms of Lemmas A.2 and A.3, or of Theorem C. The searches covered the local library, arXiv, Hexagon, Project Diderot, Zenodo, aiXiv, zbMATH Open and other bibliographic databases, GitHub, erdosproblems.com, the Plasma Erdős wiki, OEIS, theorem-statement search engines, open-problem catalogs and the open web. Each comparison below was made by one AI agent and is not audited.

- W. Chen, "Prescribing gaps between sums of two squares", hexagon:2612.01536v1 (13 Dec 2026), and the Lean project [exact-gaps-lean](https://github.com/mengxing2514/exact-gaps-lean): the lower bound F(X)/300000 that Theorem B improves. Chen's §2 and the Remark after his (21) carry out the reduction of Theorem A with an implicit constant, and his (21) is a ≪ form of the upper bound of Lemma A.2, by the same factorization 4s − 1 = qv. His Lean theorem `explicit_everywhere` gives windows of length F(Y)/299600.
- A. Kvalheim (hexagon:2612.11042v1, 29 Dec 2026) and Y. Ding, H. Li and Z. Zhang (arXiv:2612.11137v2) cite Chen and do not improve his bound.
- R. P. Bambah and S. Chowla, Proc. Nat. Inst. Sci. India 13 (1947) 101–103: n_{k+1} − n_k ≪ n_k^{1/4}, still the best unconditional upper bound. According to a secondary summary (we have not read the original), they also remark that a conjecture on primes in short intervals would give gaps ≪ n^ε.
- T. H. Chan, "Finding almost squares", Acta Arith. 121 (2006) 221–232, doi:10.4064/aa121-3-2 (arXiv:math/0502199). Theorem 1.5 gives gaps ≪ x^{1/5+ε}, conditional on a bound for twisted Salié sums (his Conjecture 4.2). This is an earlier conditional exponent below 1/4, under a different hypothesis. The exponent of Theorem C is below 1/5 exactly when θ < 2/3.
- J. Bourgain, Z. Rudnick and P. Sarnak, "Spatial statistics for lattice points on the sphere I: Individual results", Bull. Iranian Math. Soc. 43 (2017) 361–386 (arXiv:1606.05880), §6: gaps ≪ n^ε, conditional on their covering-radius Conjecture 1.8 for lattice points on spheres.
- D. A. Popov, "Voronoi's formulae and the Gauss problem", Russian Math. Surveys 79:1 (2024) 53–126, §14, states short-interval hypotheses |P(T) − P(x)| ≪ T^α U^β for the circle problem, among them Jutila's conjecture. By the truncated Voronoi formula, H(θ) appears to correspond to such a hypothesis, with H(1/2) corresponding to Jutila's conjecture (HEURISTIC; not checked in detail). Popov draws no conclusion about gaps.
- A. Kalmynin, arXiv:1706.07380, §3, says that nontrivial estimates for a Bessel-type sum of r₂ would improve the exponent 1/4. This is the route of Theorem C in qualitative form; it states no hypothesis like H(θ) and no exponent.
- C. Hooley, "On the intervals between numbers that are sums of two squares: IV", J. reine angew. Math. 452 (1994), doi:10.1515/crll.1994.452.79, an almost-all result proved by sieve methods, does not contain Theorem C.

If you know of earlier work, please open an issue.

## Lean formalization

Theorem B, Theorem A (§A.4), Lemma A.2 and the upper half of Lemma A.1 are formalized in Lean 4
(library `Erdos222Sharp/`, Lean v4.36.0, Mathlib v4.36.0 at commit `fc4f59e`). W. Chen's Lean
project [exact-gaps-lean](https://github.com/mengxing2514/exact-gaps-lean) (commit
`29110cb4838488837d1bdaa09e5d530bfe597ab5`) is a Lake dependency: its theorems
`ExactGaps.Fast.sharp_linear`, `ExactGaps.Fast.distribution` and
`ExactGaps.Fast.count_from_windows` are used as proved theorems, not as hypotheses, and are
rebuilt with this project. The library is called `Erdos222Sharp` because Chen's package already
uses the module names `Erdos222` and `Erdos222.*`.

Headline theorems (statements in [`comparator/Headline/Challenge.lean`](comparator/Headline/Challenge.lean)):

| Name | Content | Status |
|---|---|---|
| `Headline.max_gap` | Theorem B: `G(X) > F(X)/25427` for all large `X` | proved, conditional on `LandauRamanujan` |
| `Headline.many_pairs` | Theorem B: for `0 < ε ≤ 1` and large `X`, at least `X^{1-ε}` consecutive pairs in `(X/2, X)` with difference `> ε F(X)/25427` | proved, conditional on `LandauRamanujan` |
| `Headline.windows_sharp` | every window `[y, y + Y)`, `Y` large, contains an empty interval `(n - d, n)` with `d > F(Y)/25426.9` | proved, conditional on `LandauRamanujan` |
| `Headline.reduction` | Theorem A: Chen's `LinearCover c` gives, for every `η > 0`, empty intervals of length `≥ (1 - η)(c/2K) F(X)` in every window `[y, y + X)` | proved, conditional on `LandauRamanujan` |
| `Headline.survivor_upper` | Lemma A.2: `|S| ≤ (1 + η) · 2K · d · √(log 4k) / log z` | proved, conditional on `LandauRamanujan` |
| `Headline.harmonic_le` | Lemma A.1, upper half: `∑_{v ≤ V odd, v ∈ B} 1/v ≤ (1 + η) K √(log V)` | proved, conditional on `LandauRamanujan` |
| `Headline.landauK_lt` | the Landau–Ramanujan constant satisfies `K < 0.76423` | proved, unconditional |

The one hypothesis is `LandauRamanujan`, Landau's theorem: `B(x) · √(log x) / x → K`, where
`B(x)` counts the integers `1 ≤ n ≤ x` that are sums of two squares and
`K = 2^{-1/2} ∏_{p ≡ 3 (mod 4)} (1 - p^{-2})^{-1/2}` (E. Landau, Arch. Math. Phys. (3) 13 (1908),
305–312; G. H. Hardy, *Ramanujan*, Cambridge 1940, Lecture IV). It is not in mathlib and enters as
a named `Prop`, never as an axiom. The prime number theorem for primes `≡ 3 (mod 4)` is mathlib's
`Nat.tendsto_card_prime_modEq_mul_log_div_atTop`. The bound `K < 0.76423` is proved: the Euler
product over the primes `p ≡ 3 (mod 4)` below 80000 is bounded by a fixed-point computation checked
by the Lean kernel (`decide +kernel`), and the tail is bounded by `1/79999`.

So Theorem B is proved conditional on Landau's theorem alone. In the informal proof the same
input enters at Lemma A.1, through the Selberg–Delange method "as in Landau's theorem".
Theorem C, Lemma A.3, the lower half of Lemma A.1 and the
"General form" remark are not formalized; see [`ISSUES.md`](ISSUES.md), which also lists where the
Lean statements differ in form from `proof.md`.

Axioms: every headline theorem depends only on `propext`, `Classical.choice` and `Quot.sound`
(`comparator/Headline/axiom-audit.lean`). There is no `sorry` outside the challenge stubs and no
`native_decide`.

Build and check (needs `lake` and `jq`; see [`comparator/README.md`](comparator/README.md) for the
full comparator run with nanoda):

```bash
lake exe cache get
lake build Erdos222Sharp Headline
comparator/check-conformance.sh
```

A local run of leanprover/comparator (commit `865edc1`, built with Lean v4.36.0; nanoda commit
`7aa17cf`) on 2026-12-26 ended with:

```text
nanoda kernel accepts the solution
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
```

## Licence

See [`LICENSE`](LICENSE): CC BY 4.0 for text and data, MIT for code.
