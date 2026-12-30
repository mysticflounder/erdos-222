# Erdős problem 222: gaps between sums of two squares

Version 1.0.0, 30 December 2026. [doi:10.5281/zenodo.25800404](https://doi.org/10.5281/zenodo.25800404)

The argument below was written by an AI agent (Claude Opus 5.5, Anthropic) on 26 December 2026. It builds on W. Chen, "Prescribing gaps between sums of two squares", hexagon:2612.01536v1, and Chen's Lean project. No human peer review is claimed.

Sources read in full: W. Chen, "Prescribing gaps between sums of
two squares", hexagon:2612.01536v1 (13 pp., dated 13 Dec 2026; fetched from
hexagonmath.org); the Lean repository
github.com/mengxing2514/exact-gaps-lean at commit `29110cb` (14 Dec 2026), its
README, `Erdos222.lean`, `Erdos222/Foundation.lean`, `Erdos222/Supply.lean`,
`Erdos222/Windows.lean`, `ThinCover.lean`, `SmallFactors.lean` (definitions only).
This write-up reads statements of the Lean project from source; the Lean formalization in this
repository (`Erdos222Sharp/`) rebuilds it as a dependency.

Review: one adversarial AI referee (Claude Opus 5.5; `referee/0222-improve-referee1.json`, 2026-12-26) confirmed
Theorems A, B and C, each under its stated condition, and found only the side-remark errors
now corrected below.

Prior work (searches on 26 and 30 December 2026; the README lists the sources). No source
found states Theorem A with an explicit constant, Theorem B or a better constant, the sharp
forms of Lemmas A.2 and A.3, or Theorem C. Chen's §2 and the Remark after his (21) carry out
the reduction of §A.4 with an implicit constant, and his (21) is a ≪ form of the upper bound
of A.2. Conditional gap exponents below 1/4 were known before, under other hypotheses:
T. H. Chan (Acta Arith. 121 (2006), Theorem 1.5) obtains x^{1/5+ε} from a conjectured bound
for twisted Salié sums, and Bourgain, Rudnick and Sarnak (Bull. Iranian Math. Soc. 43 (2017),
§6) obtain n^ε from a covering-radius conjecture for lattice points on spheres. The exponent
of Theorem C is below 1/5 exactly when θ < 2/3. Kalmynin (arXiv:1706.07380, §3) names the
Bessel-sum route of Theorem C qualitatively. Hooley IV (Crelle 452, 1994;
doi:10.1515/crll.1994.452.79), an almost-all result by sieve methods, does not contain
Theorem C.

Notation. L = log X, J = log L = log₂X, log_j = j-fold log, T = L/J,
F(X) = log X · log₃X / √(log₄X), B = sums of two squares, "inert" = prime ≡ 3 mod 4,
K = 0.76422365… (Landau–Ramanujan constant), G(X) = largest gap between consecutive
elements of B in (X/2, X).

## Results at a glance

| # | Statement | Label |
|---|-----------|-------|
| A | Reduction: a covering theorem of Chen's shape with capacity t(X) = L^{1+o(1)} gives G(X) ≥ (1−o(1))·t(X)·log₂X/(2K√(log(d/L))) (§A.4). The survivor count it uses is asymptotically exact (A.2, A.3). | PROVEN (given the covering hypothesis) |
| B | G(X) > F(X)/25427 for all large X; at least X^{1−ε} consecutive pairs in (X/2,X) with difference > ε·F(X)/25427. Improves Chen's 1/300000 by a factor 11.8. | PROVEN, conditional on Chen's Lean theorems `Fast.sharp_linear`/`Fast.distribution` and `count_from_windows` (machine-checked by the author's CI, and rebuilt as a dependency of the Lean formalization of Theorem B, which is conditional only on Landau's theorem) |
| C | If H(θ) holds for some 1/2 ≤ θ < 3/4 (a square-root-type bound for Σ r₂(m) e(√(mx)), stated in §C), then n_{k+1} − n_k ≪_ε n_k^{(2θ−1)/(4θ−1)+ε}, an exponent below 1/4. Under H(1/2+ε): gaps ≪ n^ε. | PROVEN, conditional on H(θ) |
| D | Where Chen's log₃X and √(log₄X) come from; why the order cannot be raised inside Chen's machinery without replacing the differencing step. | HEURISTIC (an analysis of the constraints of one proof, not an impossibility theorem) |
| E | H(θ) at θ = 1/2 (up to a slowly growing factor) for 400 sampled x per dyadic Y ≤ 2¹⁵, x ∈ [Y², Y³], so only Y ∈ [x^{1/3}, x^{1/2}]; the proof also needs Y ∈ (x^{1/2}, x^{1−2α'}], which is not sampled. | EMPIRICALLY VERIFIED (sampled x only) |

No larger order than F(X) is obtained; Section D describes where Chen's method stops.
Theorem B improves the constant, and Theorem C gives a conditional exponent below 1/4.

---

## D. Anatomy of Chen's bound

### D.1 The two stages

1. **Richards stage (deterministic, modulus ≤ X).** Choose 4n ≡ 1 mod M,
   M = ∏_{p ≤ z, p inert} p^{e_p} with p^{e_p} > 4d. For 1 ≤ s < d,
   4(n−s) ≡ −(4s−1) mod p^{e_p}, so v_p(n−s) = v_p(4s−1) for every inert p ≤ z.
   As 4s−1 ≡ 3 mod 4, it has an inert prime to odd order; if one such prime is ≤ z,
   then n−s ∉ B. The *survivors* are
   S = {1 ≤ s < d : no inert p ≤ z divides 4s−1 to odd order}.
   The cost is log M ≈ z, so z ≤ (const)·L.
2. **Covering stage (random, beyond the CRT budget).** Each survivor s needs an inert
   prime q_s with q_s ∥ n−s, with n in the progression fixed by stage 1.
   Chen's Theorem 3 (Lean: `LinearCover c`) does this for
   |S| ≤ c·T·log₃X = c·L·log₃X/log₂X survivors.

### D.2 Where √(log₄X) comes from (PROVEN, §A)

With d = kz and 4d < z², every survivor has 4s−1 = q·v with q > z inert prime and
v < 4k an odd element of B. Hence

  |S| = (1+o(1))·2K·d·√(log 4k)/log z        (d/z → ∞, log k = o(log z)).

The factor √(log 4k) is the harmonic sum Σ_{v ≤ 4k, v odd, v∈B} 1/v ~ K√(log 4k).
Since z ≤ L·O(1) and d ≍ L·log₃X/√(log₄X), k ≍ log₃X/√(log₄X) and
√(log 4k) ~ √(log₄X). So the √(log₄X) loss is the density of the cofactors v,
and it is not an artifact of the estimate: the lower bound matches (§A.3).

### D.3 Where log₃X comes from (HEURISTIC reading of Chen §3–5)

Chen's capacity is t ≈ b·D slots, with D blocks of b slots each; block i uses
primes in [LUᵢ, 2LUᵢ], Uᵢ = L^{ρᵢ}.

* **Block size b ≍ T.** In one block the prime squares multiply to L^{4b(1+o(1))};
  the j = 0 count in Lemma 7 needs L^{16b}(2J²)^b ≤ X^{δ/4}, and the recovery step
  (Lemma 6) needs L^{−64b} > 2X^{−δ/4}, i.e. b < δT/256. So b = O(δT): one block
  holds a CRT budget's worth of slots.
* **Number of blocks D ≍ log J = log₃X.** This is the source of the log₃X.
  The differencing recurrence (12) maps ℓ centres at level j to 2ℓ−2d centres at
  level j−1. So block i, with r = D−i later blocks, can keep only
  mᵢ ≈ b·2^{−r} centres, and its saving is L^{−c·ρᵢ·b·2^{−r}}. The positive
  part of the exponent in (15) is b·2^{−r}ρᵢ·Σ_v(2/κ)^v/2 when ρ_{i+1}/ρᵢ = 1/κ.
  It stays below the saving only if κ > 4 (Chen takes κ = 32 and has a
  floor loss). The weakest block is i = D (r = 0). Its saving
  exp(−c·b·ρ_D·J) must beat the Ryser prefactor (8L)^t/t! = exp((1+o(1))·t·log J)
  from §5, with t ≈ bD. So it needs

    ρ_D·J ≫ D·log J,  with ρ_D ≤ ρ₁·κ^{1−D},  ρ₁ ≤ 1,

  which forces D ≤ (1+o(1))·log J / log κ < log J / log 4.
  Hence t ≪ δT·log J, and with |S| ≍ d√(log₄X)/J we get
  d ≍ L·log₃X/√(log₄X) = F(X).

### D.4 Attempts to raise the order, and where each one stops

1. **More blocks (D ≫ log J).** This stops at the inequality ρ_D J ≫ D log J with
   ρ_D ≤ κ^{1−D}, κ > 4. The cause is that each van der Corput / Cauchy–Schwarz
   differencing step halves the number of centres (the factor 2^{−r} in (15)). A
   proof with D ≫ log J blocks needs a distribution estimate for the weight (17)
   without repeated differencing, for example a dispersion or large-sieve bound for
   the random-prime weight. None is available to us. (Status: open.)
2. **Bigger blocks (b ≫ T).** This stops at b < δT/256 (the recovery Lemma 6:
   two rationals with denominators ≤ L^{32b} must be separated by more than
   2X^{−δ/4}) and at L^{16b} ≤ X^{δ/4} (Lemma 7, j = 0). Both are CRT-type counts
   inside a block.
3. **Slots that cover several labels.** If q ∥ n−s and q ∥ n−s' then q | s−s'.
   Chen's slot primes exceed LJ² > d, so each slot covers one label. Slot primes
   below d would need L·Uᵢ < d, i.e. ρᵢ·J < log(d/L) ≈ log₄X. That contradicts
   ρᵢ ≥ ρ_D ≫ D log J / J from item 1, since D log J ≫ log₄X.
4. **FGKMT-type covering with deterministic primes p ∈ (z, d)** (HEURISTIC).
   A class mod p meets ≈ (d/p)·√(log k)/J survivors on average, and d/p ≤ k = O(log₃X).
   Even with a Maynard–Tao gain of log(d/p) hits per prime, the ≈ L/(2J) primes
   that the remaining modulus budget allows cover ≈ L·log k/J survivors. Matching
   this with |S| ≍ d√(log k)/J gives d ≲ L√(log k), i.e. k ≲ √(log k), so k stays
   bounded. In the prime-gap problem FGKMT gain because the tuple length y/p grows
   like log x·log₃x/log₂x. Here the analogue d/p is only O(log₃X), and the
   deterministic budget is already spent by the Richards stage.
5. **Fewer survivors.**
   (a) Another Richards rational a/m (n ≡ a/m mod p^{e}) gives survivors
       a − ms = q·v with v ≤ md/z, so |S| ≍ (d/J)√(log(md/z)). The least admissible
       m is 4 (a − ms ≡ 3 mod 4 for every s is needed), so nothing is gained.
   (b) A 2-adic condition on n. Every class of n mod 2^e makes the odd part of n−s
       ≡ 3 mod 4 for a set of s of density exactly 1/2. This removes about half the
       survivors, a constant factor only. It is not available through Chen's
       `LinearCover`, which fixes 4n ≡ 1 mod M with M odd and gives no control
       of n mod 4.
   (c) The √(log 4k) factor is forced by the matching lower bound in §A.3.
       Any scheme of the form "Richards with modulus ≤ X, then one covering prime per
       survivor" loses exactly this factor.
6. **First-moment comparison (HEURISTIC).** Chen's weight (17) lets any slot serve
   any label (it averages over bijections). For a model random n, a label s fails
   only when n−s has no inert q ∥ n−s with q in (LJ², X^{ε}). In the Kubilius model
   that has probability ≍ (log(LJ²)/(ε L))^{1/2} = (J/L)^{1/2}·O_ε(1). So if the
   weight stayed equidistributed for any number of slots, the first moment would
   allow capacity up to t ≍ L/(J/L)^{1/2} = L^{3/2}/J^{1/2}, the capacity that the
   conjectured order (log X)^{3/2} needs (since |S| ≍ d√(log k)/J with
   √(log k) ≍ √J there). The order F(X) is therefore an analytic limit (item 1),
   not a combinatorial one.

Conclusion: within Chen's method the order is
capacity × J / √(log₄X), and the capacity T·log₃X is fixed by the inequality in
item 1. A larger order needs a new distribution theorem for the weight (17)
with ≫ log₃X blocks, or a covering stage in which one prime serves many
survivors. Neither was found.

---

## A. Reduction lemma and survivor count

**Hypothesis Cover(c)** (this is Chen's Lean definition `Fast.LinearCover c`,
read from `Erdos222/Foundation.lean`). For all large integers X, every y ≥ 0, every
odd M with log M ≤ (log X)/8, and every finite S ⊂ ℕ with 0 < s ≤ c·log₃X·log X
for s ∈ S and |S|·log log X ≤ c·log₃X·log X, there is n with
2X/3 + y < n < 3X/4 + y, 4n ≡ 1 (mod M), and for every s ∈ S an inert prime q with
q | n−s and q² ∤ n−s.

Lean status (read from source): `Fast.sharp_linear Fast.distribution` proves
Cover(c) for every c > 0 with 24000·(log 2)·c < 1, and `linear_cover_numeric`
records c = 1/17000.

### A.1 Lemma (harmonic sum over odd sums of two squares). PROVEN.

Σ_{v ≤ V, v odd, v ∈ B} 1/v = (1+o(1))·K·√(log V) as V → ∞.

*Proof.* Let B\_odd(x) = #{v ≤ x : v odd, v ∈ B}. The Dirichlet series
Σ\_{v odd ∈ B} v^{−s} = ∏\_{p≡1(4)} (1−p^{−s})^{−1} · ∏\_{p≡3(4)} (1−p^{−2s})^{−1}
= [ζ(s)(1−2^{−s})L(s,χ₄)]^{1/2}·∏\_{p≡3(4)}(1−p^{−2s})^{−1/2}.
The Selberg–Delange method (as in Landau's theorem) gives
B\_odd(x) ~ C x/√(log x) with C = G/Γ(1/2), where
G = lim\_{s→1}(s−1)^{1/2}·(series) = (½·π/4)^{1/2}·∏\_{p≡3}(1−p^{−2})^{−1/2}.
Landau's constant is K = 2^{−1/2}∏\_{p≡3}(1−p^{−2})^{−1/2}, so G = (√π/2)·K and
C = K/2. Consistency check: B = ⋃\_a 2^a·B\_odd gives B(x) ~ Σ\_a C·x/(2^a√log x)
= 2C·x/√(log x) = K x/√(log x), which is Landau's theorem. Partial summation then gives
Σ\_{v≤V} 1/v = B\_odd(V)/V + ∫₁^V B\_odd(t)t^{−2}dt
= (1+o(1))·(K/2)·∫^V dt/(t√(log t)) = (1+o(1))·K√(log V). ∎

Numerics (survivors.py): ratio of the sum to K√(log V) is 1.131, 1.052, 1.037,
1.028, 1.022, 1.019 at V = 10¹,…,10⁶ (EMPIRICALLY VERIFIED that the ratio is decreasing towards 1 in this range).

### A.2 Lemma (survivor upper bound). PROVEN.

Let z → ∞, d = kz with k → ∞, log k = o(log z) and 4d < z². Then
|S| ≤ (1+o(1))·2K·d·√(log 4k)/log z.

*Proof.* Take s ∈ S. Since 4s−1 ≡ 3 (mod 4), 4s−1 ∉ B, so some inert p has
v_p(4s−1) odd. Every inert p ≤ z has even valuation, so p > z. As 4s−1 < 4d < z²,
4s−1 has at most one prime factor > z counted with multiplicity. Hence 4s−1 = q·v
with q > z an inert prime and v = (4s−1)/q. All prime factors of v are ≤ z, every
inert prime in v has even exponent, and v is odd, so v ∈ B, v odd, v < 4d/z = 4k.
The map s ↦ (q, v) is injective. For fixed v the number of q is at most
π(4d/v; 4, 3). Put y = 4d/v. Then y > z, and by the prime number theorem for
progressions π(y;4,3) ≤ (1+η)·y/(2 log y) ≤ (1+η)·2d/(v log z) once z ≥ y₀(η).
Summing over v and applying A.1 with V = 4k:
|S| ≤ (1+η)(2d/log z)·(1+η)K√(log 4k). ∎

### A.3 Lemma (matching lower bound). PROVEN.

Under the same hypotheses, |S| ≥ (1−o(1))·2K·d·√(log 4k)/log z.

*Proof.* Take ε > 0. For odd v ∈ B with v ≤ k^{1−ε} and an inert prime q with
z < q ≤ (4d−5)/v, put s = (qv+1)/4. Then qv ≡ 3·1 ≡ 3 mod 4 (odd v ∈ B forces
v ≡ 1 mod 4), so s is an integer, and 1 ≤ s ≤ d−1. Also 4s−1 = qv has even
valuation at every inert p ≤ z, so s ∈ S. Distinct pairs give distinct s, because
q is the unique prime factor > z. The count is
Σ_v [π((4d−5)/v;4,3) − π(z;4,3)]. Here (4d−5)/v ≥ 3z·k^{ε}, so the subtracted
term is o of the first, and log((4d)/v) ≤ log z + log 4k = (1+o(1)) log z. So the
count is ≥ (1−o(1))(2d/log z)·Σ_{v≤k^{1−ε}} 1/v = (1−o(1))(2d/log z)·K√((1−ε)log k),
by A.1. Let ε → 0. ∎

Numerics (survivors.py, exact counts). For (z,k) = (2000,8), (2000,64),
(2000,500), (20000,16), (20000,90) and (100000,20), the ratio |S|/(2K d√(log 4k)/log z)
is 0.72, 0.67, 0.61, 0.75, 0.71 and 0.76. This is consistent with A.2, and the
shortfall is the expected log(4d/v) > log z effect at these small z.
These checks are EMPIRICALLY VERIFIED; the asymptotic statements rest on the proofs.

### A.4 Reduction. PROVEN (given Cover(c)).

If Cover(c) holds, then for every η > 0 and all large X, every interval
[y, y+X) contains n, d with y+d ≤ n, (n−d, n) ∩ B = ∅ and
d ≥ (1−η)·(c/(2K))·F(X).

*Proof.* Fix η and choose η₁ > 0 small with (1+η₁)⁴ < 1/(1−η). Put L = log X,
z = ⌊L/(8(1+η₁)²)⌋ and d = ⌊(1−η)·c·L·log₃X/(2K√(log₄X))⌋, k = d/z (not
necessarily an integer; only d < z²/4 and the bounds below are used).
Then k ≍ log₃X/√(log₄X) → ∞, log 4k = (1+o(1))·log₄X, and log k = o(log z).

* *Modulus.* Let M = ∏_{p≤z, p inert} p^{e_p}, with e_p least such that
  p^{e_p} > 4d. Then M is odd and e_p·log p ≤ log(4d) + log p, so
  log M ≤ π(z;4,3)·log 4d + θ(z;4,3)
  ≤ (1+η₁)(z/(2 log z))(log z + log 4k) + (1+η₁)z/2 ≤ (1+η₁)²z ≤ L/8
  for large X.
* *Labels.* Take S as above. Its elements are < d ≤ c·log₃X·L. By A.2,
  |S|·log log X ≤ (1+η₁)²·2K·d·√(log 4k)·(log L/log z). The factors √(log 4k)/√(log₄X)
  and log L/log z tend to 1, so for large X this is ≤ (1+η₁)³·(1−η)·c·L·log₃X
  ≤ c·L·log₃X.
* *Conclusion.* Cover(c) gives n ∈ (2X/3+y, 3X/4+y) with 4n ≡ 1 (mod M) and, for
  s ∈ S, an inert q with q ∥ n−s, so v_q(n−s) = 1 and n−s ∉ B. For s ∉ S with
  1 ≤ s < d there is an inert p ≤ z with v_p(4s−1) odd. As 4n ≡ 1 mod p^{e_p} and
  v_p(4s−1) < e_p, we get v_p(4(n−s)) = v_p(4s−1), so n−s ∉ B. Finally
  n > 2X/3 + y > y + d. ∎

**General form.** Suppose Cover(c) is replaced by a covering hypothesis Cover[t]
of the same shape. It allows any S with |S| ≤ t(X) and labels up to λ(X) ≥ d,
for the same M and window. The same proof, with d chosen so that
2K·d·√(log 4k)/log z = (1−η)·t(X), gives

  d = (1−o(1))·t(X)·log₂X / (2K·√(log(d/z))),

provided k = d/z → ∞ and log k = o(log₂X), which holds for t(X) = L^{1+o(1)}.
This is the rule "order = capacity × J / √(log(d/L))" used in D. With Chen's
t = c·L·log₃X/log₂X it returns c·F(X)/(2K). (PROVEN under Cover[t]; the proof is
A.4 verbatim.)

---

## B. Improved explicit constant

**Theorem B.** For all sufficiently large X,
G(X) > F(X)/25427. For each fixed 0 < ε ≤ 1 and all X large in terms of ε,
at least X^{1−ε} distinct consecutive pairs of B in (X/2, X) have difference > ε·F(X)/25427.

Label: PROVEN, conditional on the Lean theorems `ExactGaps.Fast.sharp_linear`,
`ExactGaps.Fast.distribution` and `ExactGaps.Fast.count_from_windows` at commit
29110cb (machine-checked per the repository's CI and audit files, and rebuilt as a
dependency of the Lean formalization in `Erdos222Sharp/`). With only the stated `linear_cover_numeric` (c = 1/17000) the same proof gives
F(X)/25984.

*Proof.* `sharp_linear distribution` gives Cover(c) for every c < 1/(24000 log 2).
Here 24000·log 2·2K = 25426.53…, so we can pick c < 1/(24000 log 2) and η > 0 with
(1−η)·c/(2K) > 1/25426.9. A.4 then gives, for every large X and every y,
n, d with y+d ≤ n < y+X, EmptyInterior(n,d) and d > F(X)/25426.9.
This is the hypothesis `windows` of `count_from_windows` with constant
c' = 1/25426.9 (`fullScale` = F). That lemma, with β = 1/25427 < c', gives the
count of pairs. Taking ε = 1 gives at least one pair, so G(X) > F(X)/25427, as in
`maximum_full_rate`. ∎

**Comparison with Chen.** Chen's Lean proof (`Windows.lean`, `explicit_everywhere`)
uses z = ⌊L/512⌋, counts all primes (π(m)·log m ≤ 7m/5) rather than primes ≡ 3 mod 4,
and bounds the harmonic sum by 2√(1+2 log 4k). Its survivor bound is
|S|·log z ≤ (56/5)·k·√(1+2 log 4k)·z ≈ 15.8·d·√(log k), against the sharp
2K·d·√(log 4k) ≈ 1.53·d·√(log k) of A.2. The factor 300000/25427 = 11.80 splits as
15.839/1.5284 = 10.363 (survivor bound), times 17000/16635.53 = 1.0219 (c = 1/17000 → c ↑ 1/16635.5),
times a residual 1.114. The residual is (3/2)/√2 = 1.061 (`sharp_length` bounds
√(1+2 log 4k) by (3/2)√(log A)), the 51/50 factor, the 584/575 and 513/512 roundings
and 299600 → 300000. The cutoff z does not enter the leading constant:
the requirement |S|·log log X ≤ c·L·log₃X contains z only through log z ~ log L and
√(log(d/z)) ~ √(log₄X).

**Limit of this reduction.** By A.3 the survivor count is sharp. So with Cover(c) as a
black box, c/(2K) is the best constant obtainable from the Richards stage with the
rational 1/4. Further gains need either a larger c, which means reworking Chen's
`Distribution` layout (constants 2¹⁸, 16-fold separations, R = 2¹⁸D²2^{6D}; not
attempted), or a 2-adic condition on n (factor about 2 in d, D.4 item 5b), which
`LinearCover` as stated does not provide.

A wider range of d in Chen's Theorem 1 is not treated here. Lemma A.2 improves
Chen's (21) by the same factor, but Theorem 1's c is not explicit.

---

## C. Conditional upper bound below n^{1/4}

**Hypothesis H(θ).** For every ε > 0, uniformly for real x ≥ 2 and
1 ≤ Y < Y' ≤ 2Y ≤ x,

  |Σ_{Y < m ≤ Y'} r₂(m)·e(√(m x))| ≪_ε x^ε·Y^θ,     e(t) = exp(2πit).

Remarks. H(1) is trivial. Theorem C only uses θ ≥ 1/2; whether H(θ) fails for
θ < 1/2 is not settled here (for x = t² the terms m = j² contribute Σ r₂(j²) ≫ Y^{1/2},
but that alone does not exclude cancellation against the other terms). The proof
applies H(θ) for Y up to M₀ = n^{1−2α'+2ε}, which exceeds x^{1/2} since α' < 1/4. For
Y ≤ x^{1/2} the phase has derivative √(x/m)/2 ≥ x^{1/4}/2 per step, both van der Corput
processes lose, and no bound with θ < 1 is known to us. H(θ) for θ < 3/4 is neither
known nor known false. By Voronoi summation the block sum is about x^{−1/4}Y^{3/4} times
a centered count of r₂ over |m' − x| ≲ √(x/Y), so H(θ) is a short-interval statement
about lattice points near the circle of radius √x, of the same kind as the
conclusion (HEURISTIC).
Square-root cancellation (θ = 1/2+ε) is what random phases give.

**Theorem C.** Assume H(θ) with 1/2 ≤ θ < 3/4. Put α(θ) = (2θ−1)/(4θ−1)
(so α < 1/4, α(1/2) = 0, α(0.6) = 1/7, α(0.7) = 2/9). Then for every α' > α(θ)
and all large n, the interval (n, n + n^{α'}) contains a sum of two squares. Hence
n_{k+1} − n_k ≪_{α'} n_k^{α'}.
Label: PROVEN, conditional on H(θ).

*Proof.* Fix w ∈ C_c^∞((0,1)), w ≥ 0, ∫w = 1, and put h = n^{α'} ≤ n.
Let F(v) = w((|v|²−n)/h) on ℝ². It is smooth with compact support, so Poisson gives
S := Σ_{v∈ℤ²} F(v) = Σ_{k∈ℤ²} F̂(k). If S > 0, some a²+b² lies in (n, n+h).

*Zero frequency.* F̂(0) = ∫F = π∫₀^∞ w((r−n)/h)dr = πh.

*Other frequencies.* For |k|² = m ≥ 1, the Hankel transform with r = ρ² gives
F̂(k) = π∫w((r−n)/h)J₀(2π√(m r))dr = πh∫₀¹w(u)J₀(2π√(m x_u))du, with x_u = n+hu.
Write J₀(z) = Re[(2/(πz))^{1/2}e^{−iπ/4}ω(z)e^{iz}] with ω^{(j)}(z) ≪_j z^{−j}
for z ≥ 1 (Hankel's integral for H₀^{(1)}). Here e^{iz} = e(√(m x_u)).

*(i) Large m.* Put M₀ = n^{1+2ε}h^{−2} and Φ(u) = √(m x_u). Then
Φ'(u) = h√m/(2√(x_u)) ≥ h√(m/(8n)), and Φ''/Φ' = −h/(2x_u) = O(1). The amplitude
A(u) = w(u)z^{−1/2}ω(z) has A^{(i)} ≪_i (mn)^{−1/4}, since dz/du = 2πΦ' and
Φ'/z = h/(2x_u) ≤ 1. Integrating by parts j times gives
F̂(k) ≪_j h(mn)^{−1/4}(h√(m/n))^{−j}. For m > M₀ we have h√(m/n) ≥ n^ε(m/M₀)^{1/2}.
With r₂(m) ≪ m^{ε} and j ≥ 4, the sum over m > M₀ is
≪ h·n^{−1/4−jε}·M₀^{3/4+ε} ≤ h·n^{1/2+3ε−jε}, which is ≪ h·n^{−1} once j > 3 + 2/ε.

*(ii) m ≤ M₀, dyadic Y.* Bring the m-sum inside the u-integral:
Σ_{Y<m≤2Y} r₂(m)F̂(m) = πh·Re[e^{−iπ/4}∫w(u)Σ_m r₂(m)a_u(m)e(√(m x_u))du],
where a_u(t) = (2/(πz))^{1/2}ω(z) and z = 2π√(t x_u). On [Y, 2Y],
|a_u| ≪ (Yn)^{−1/4} and |a_u'(t)| ≪ (Yn)^{−1/4}/t, so the total variation is
≪ (Yn)^{−1/4}. Partial summation and H(θ) at x = x_u ∈ [n, 2n] (note Y ≤ M₀ ≤ n
once ε < α') bound the inner sum by ≪ (Yn)^{−1/4}·n^ε·Y^θ. Hence the block is
≪ h·n^{−1/4+ε}·Y^{θ−1/4}.

*(iii) Total.* Summing over the O(log n) dyadic Y ≤ M₀ (θ ≥ 1/2 > 1/4):
S = πh + O(h·n^{−1/4+2ε}·M₀^{θ−1/4}) + O(h n^{−1}). With h = n^{α'},
M₀ = n^{1−2α'+2ε}, the relative error has exponent
−1/4 + (1−2α')(θ−1/4) + O(ε). This is negative when (1−2α') < 1/(4θ−1), i.e.
when α' > (2θ−1)/(4θ−1), after taking ε small. Then S > 0 for large n. ∎

Remarks (HEURISTIC). The same proof with the trivial H(1) gives only α = 1/3, which is
weaker than Bambah–Chowla. The Fourier route uses only the size of the dual sum,
while Bambah–Chowla use the row a = ⌊√n⌋ directly. The threshold θ = 3/4 is the
point where the two meet, and it matches the barrier in the note: square-root
cancellation is the natural input in each region.

Empirical check (dual_sums.py). For Y = 2⁸,…,2¹⁵ and 400 sampled x ∈ [Y²,Y³]
per Y, both uniform reals and perfect squares, the quantity
max_{Y'}|Σ_{Y<m≤Y'}r₂(m)e(√(mx))| has sample maximum between 14.6·Y^{1/2} and
21·Y^{1/2}, with no visible power growth. The ratio to Y^{3/4} falls from 4.3 to
1.4. Label: EMPIRICALLY VERIFIED for these samples only; it says nothing about
sup over x, which is what H(θ) needs. The samples have Y ∈ [x^{1/3}, x^{1/2}];
the proof also uses Y ∈ (x^{1/2}, x^{1−2α'}], which they do not test.

---

## Files

* `survivors.py`: harmonic-sum and exact survivor counts (A.1–A.3 numerics).
* `dual_sums.py`: sampled dual sums for H(θ) (C numerics).
Run with `uv run --with numpy python <file>`.
