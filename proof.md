# Erdős #222: a longer-gap lower bound for sums of two squares

Status of every claim below: **PROVEN (1 referee report, all confirmed: verify/0222-proof1.json)** unless labelled otherwise.

## Statement

Let `n_1 < n_2 < ...` be the positive integers that are sums of two squares, and for
`X ≥ 2` let `g(X)` be the largest gap `n_{i+1} − n_i` with `n_{i+1} ≤ X`.

**Theorem 1.** `limsup_{i→∞} (n_{i+1} − n_i) / log n_i ≥ 0.882`. More precisely, for every
integer `ℓ ≥ 5`, `g(X) ≥ (c_ℓ − o(1)) log X` with `c_ℓ = 1/(κ_ℓ − μ_ℓ)`, where `κ_ℓ` and `μ_ℓ` are
the explicit constants of (3.2) and (6.3). For `ℓ = 12`: `κ_12 = 1.151733…` (exact rational),
`μ_12 = 0.018616…`, so `c_12 = 0.88252…`. As `ℓ → ∞`, `κ_ℓ → 449/390` and `c_ℓ → 0.8828…`.

The previous record is `390/449 = 0.86859…` (Dietmann–Elsholtz–Kalmynin–Konyagin–Maynard,
IMRN 2022; arXiv 1810.03203 and 1906.09100). Theorem 1 does not change the upper bound
`n_{i+1} − n_i ≪ n_i^{1/4}` (Bambah–Chowla), and it does not settle Problem 222, which asks
for the true order of the gaps.

**Proposition 2 (natural classes are exhausted).** In the construction of §3 with any
2-adic class `y ≡ a_2 (mod 2^ℓ)`, a prime `p ≡ 3 (mod 4)` with `p ≤ 4k/13` can never be
dropped. Consequently the cost `κ` of any construction of this type (Richards' class
`4y ≡ −1` at every odd prime, any `a_2`) is at least `2∫_0^1 (1 − d(⌊1/u⌋)) du` with
`d(m) = 0` for `m ≥ 13`. The values `d(1) = 1/2, d(5) = 1/4, d(9) = 1/16` (limits as `ℓ → ∞`)
are **EMPIRICALLY VERIFIED** for `a_2 < 256`, `ℓ ≤ 16` (`densities.py`), which makes 390/449
the optimum among such constructions. Improving 390/449 therefore needs primes that do
not take Richards' class. Theorem 1 does exactly this.

## 1. Notation and the results used

- `S_ℓ = {2^a b mod 2^ℓ : 0 ≤ a ≤ ℓ−2, b ≡ 3 (mod 4)}`. If `n mod 2^ℓ ∈ S_ℓ` then `n` is not
  a sum of two squares ([DE, Lemma 1]: `n = 2^a·(odd ≡ 3 mod 4)`). Call `j` *blocked* if
  `j mod 2^ℓ ∈ S_ℓ`.
- `M = 2^{ℓ+2}`, `τ(j) = 4j − 1`. `A = {x mod M : x ≡ 3 (4), ((x+1)/4) mod 2^ℓ ∈ S_ℓ}`; so `j` is
  blocked exactly when `τ(j) mod M ∈ A`. `R1 = {x mod M : x ≡ 3 (4)} \ A`.
  `RQ = {x ∈ A : 5x mod M ∈ A}`, `R9 = {x ∈ RQ : 9x mod M ∈ A}`.
- `σ := {1, 5, 9, 13, 17, 25, …}` is the set of odd sums of two squares. For `p ≡ 3 (mod 4)`
  and `m ≥ 1`, if `mp ≡ 3 (mod 4)` and `p` is the only prime `≡ 3 (mod 4)` with odd exponent in
  `mp`, then `m ∈ σ`.

**[KK] Kalmynin–Konyagin, arXiv 1906.09100v2, Proposition 1 and Theorem 2** (read in full).
Proposition 1: suppose that for large `Y` there are `P(Y)` with no prime factor `≡ 1 (mod 4)`,
`Y ≤ P(Y) ≤ Φ(Y)/2` (`Φ` continuous, increasing), and `a(Y) ≤ P(Y)` such that for each
`1 ≤ j ≤ Y` either (1) some odd prime `p` and odd `κ` satisfy `p^{κ+1} | P(Y)` and
`a(Y) + j ≡ p^κ a_j (mod P(Y))` with `p ∤ a_j`, or (2) `2^{κ+2} | P(Y)` and
`a(Y) + j ≡ 2^κ(4m−1) (mod P(Y))`. Then `g(X) ≥ Φ^{−1}(X)`. Theorem 2: if moreover
`log Φ(Y) = o(Y log Y)`, `Y ≤ Φ(Y)^ε` for every `ε > 0`, and
`lim_{ε→0} limsup_Y log P(Y, ε)/log P(Y) = 0`, where `P(Y, ε)` is the part of `P(Y)` composed of primes
`≤ εY`, then `g(X) ≥ Φ^{−1}(X^{2−ε})` for every `ε > 0` and large `X`.
(Condition (1) says exactly that `v_p(a(Y)+j) = κ` is odd and `p^{κ+1} | P(Y)`: take
`a_j = (a(Y)+j)/p^κ`.)

**[DE] Dietmann–Elsholtz, arXiv 1810.03203v2, §2** (read in full): the construction of §3
below with their sets `B ⊆ RQ`, `C ⊆ R9`; it gives `log P ≤ (449/195 + ε)k`.

**[GT] Green–Tao, Linear equations in primes, Ann. of Math. 171 (2010); arXiv math/0606088**
(read: Conjecture 1.2, Definition 1.5, Main Theorem, abstract). For a system
`Ψ = (ψ_1, …, ψ_t)` of affine-linear forms on `Z^d` of complexity at most 1, size `‖Ψ‖_N ≤ L`,
and a convex body `K ⊆ [−N, N]^d`,
`Σ_{n ∈ K∩Z^d} ∏_i Λ(ψ_i(n)) = β_∞ ∏_p β_p + o_{t,d,L}(N^d)`, with
`β_∞ = vol(K ∩ Ψ^{−1}(R_+^t))` and `β_p = E_{n ∈ (Z/p)^d} ∏_i Λ_{Z/p}(ψ_i(n))`,
`Λ_{Z/p}(b) = p/(p−1)` if `p ∤ b`, else `0`. The abstract states that the needed inputs
GI(1), MN(1) are classical, so complexity `≤ 1` is unconditional (complexity 1 is the circle
method case). Complexity `≤ s` means: for each `i`, the other forms split into `s+1`
classes none of whose affine spans contains `ψ_i`.

PNT in arithmetic progressions to the fixed modulus `M` is used for prime sums.

## 2. Two elementary facts

**Lemma 2.1.** Let `p ≡ 3 (mod 4)` be prime, `1 ≤ j ≤ k`, and suppose `v_p(4j−1)` is odd and
`p` is the only prime `≡ 3 (mod 4)` with odd exponent in `4j − 1`, and `p > 4k/13`. Then
`4j − 1 = mp` with `m ∈ σ ∩ {1, 5, 9}`; if `p > 4k/9` then `m ∈ {1, 5}`; if `p > 4k/5` then `m = 1`.

*Proof.* `p^3 > 4k` so `v_p = 1`, and `4j−1 = mp` with `m < 13`. Since `p ≡ 3` and `4j−1 ≡ 3`
(mod 4), `m ≡ 1 (mod 4)`; by the uniqueness hypothesis `m ∈ σ`. The remaining bounds follow
from `mp ≤ 4k − 1`. ∎

**Lemma 2.2 (Proposition 2, first sentence).** For any `a_2`, any `p ≡ 3 (mod 4)` and the four
integers `j_i = (m_i p + 1)/4`, `m_i ∈ {1, 5, 9, 13}`, at least one of `a_2 + j_i` is `≡ 1 (mod 4)`,
hence not blocked.

*Proof.* `j_{i+1} − j_i = p` is odd, so `a_2 + j_1, …, a_2 + j_4` are four consecutive terms of
an arithmetic progression with odd difference and meet every residue class mod 4. A number
`≡ 1 (mod 4)` has odd part `≡ 1 (mod 4)` and `a = 0 ≤ ℓ − 2`, so it is not in `S_ℓ`. ∎

So a prime `p ≤ 4k/13` with `13p ≤ 4k − 1` always has an unblocked natural `j`, for which,
when `13p` and the other `m_i p` have no further odd-power prime `≡ 3 (mod 4)` (true for
`m_i ∈ σ`), `p` is the only cover. This is the "C ∩ 13C = ∅" remark of [DE] for every 2-adic
class.

## 3. The base construction

Fix `ℓ ≥ 5`; let `k → ∞`. Keep the following primes `p ≡ 3 (mod 4)`, `p ≤ 4k`, each with exponent
`β(p) + 1`, where `β(p) = max{β : p^β ≤ 4k}`:

- every `p ≤ 4k/13`;
- `p ∈ (4k/13, 4k/9]` with `p mod M ∉ R9`;
- `p ∈ (4k/9, 4k/5]` with `p mod M ∉ RQ`;
- `p ∈ (4k/5, 4k]` with `p mod M ∉ A`.

Let `P_0 = 2^ℓ ∏_{kept} p^{β(p)+1}` and choose `y ∈ [1, P_0]` with `y ≡ 0 (mod 2^ℓ)` and
`4y ≡ −1 (mod p^{β(p)+1})` for every kept `p`.

**Lemma 3.1.** For every `1 ≤ j ≤ k`, KK's condition (1) or (2) holds for `a = y`, `P = P_0`.

*Proof.* If `j` is blocked, `y + j ≡ j ∈ S_ℓ (mod 2^ℓ)` gives (2). Otherwise `τ(j) ≡ 3 (mod 4)`
has a prime `p ≡ 3 (mod 4)` with odd exponent `γ ≤ β(p)`. If some such `p` is kept,
`4(y+j) ≡ 4j−1 (mod p^{β+1})` gives `v_p(y+j) = γ` and (1). Suppose none is kept; then
every such `p` exceeds `4k/13`, and since `(4k/13)^2 > 4k` there is exactly one, so
Lemma 2.1 applies. If `p > 4k/5`, `τ(j) = p` and `p mod M = τ(j) mod M ∉ A` (j unblocked), so
`p` is kept. If `p ∈ (4k/9, 4k/5]` and `p mod M ∈ RQ`, then `p, 5p ∈ A` mod `M`, so
`τ(j) ∈ {p, 5p}` lies in `A` and `j` is blocked; contradiction. The case `(4k/13, 4k/9]`
with `R9` is the same with `{p, 5p, 9p}`. ∎

**Cost.** By the prime number theorem in progressions mod `M`, with `d_A, d_Q, d_9` the
proportions of `A, RQ, R9` among the `M/4` classes `≡ 3 (mod 4)`,

`Σ_{kept p > δk} log p = (κ_ℓ + o_δ(1) + o(1)) k`, (3.1)

`κ_ℓ = 2[1/13 + (1/9 − 1/13)(1 − d_9) + (1/5 − 1/9)(1 − d_Q) + (4/5)(1 − d_A)]`. (3.2)

`densities.py` computes `d_A, d_Q, d_9` exactly; for `ℓ = 12`:
`d_A = 2047/4096, d_Q = 1023/4096, d_9 = 255/4096`, `κ_12 = 1.151733…`; the limits are
`1/2, 1/4, 1/16` and `κ_∞ = 449/390` (which reproduces [DE]+[KK], a check of the code).

## 4. Free primes and the pairing

`Q := {q prime : 4k/9 < q ≤ 4k/5, q mod M ∈ RQ}`: primes not kept in §3.
`V := {r ∈ [1, k] : 4r−1 prime, 4k/5 < 4r−1 ≤ 4k, (4r−1) mod M ∈ R1}`.
For `r ∈ V` the prime `p_r := 4r−1` is kept (`R1 ∩ A = ∅`), and by Lemma 2.1 its only natural
`j` is `r` (`5p_r > 4k`). For `q ∈ Q` let `E_q := {{r, r+q} : r ∈ V, r + q ∈ V}`.

**Lemma 4.1 (modified construction).** Let `M* ⊆ Q` and `e_q = {r_q, r_q + q} ∈ E_q` (`q ∈ M*`)
be pairwise disjoint. Remove `p_{r_q}`, `p_{r_q+q}` from the kept set, add `q` with exponent 2
(`q > 2√k`, so `β(q) = 1`), and replace the congruence system by: the old conditions for the
remaining kept primes, `y ≡ 0 (mod 2^ℓ)`, and `y ≡ q − r_q (mod q^2)` for `q ∈ M*`. Then
Lemma 3.1 holds for the new `y` and the new modulus `P_1`, and
`log P_1 ≤ log P_0 − 2|M*| log(4k/5)`.

*Proof.* The moduli are pairwise coprime (`q ∉` kept set; `q ≤ 4k/5 <` removed primes).
A removed prime `p_r` covered only `j = r` (Lemma 2.1), and that `r` lies in some `e_q`;
`y + r_q ≡ q` and `y + r_q + q ≡ 2q (mod q^2)`, so `v_q(y+j) = 1` for both, which is (1)
with `κ = 1`, `q^2 | P_1`. Disjointness means no `j` loses its cover twice. All other `j` keep
their old cover. Each `q` changes `log P` by `2 log q − 2 log p_{r_q} − 2 log p_{r_q+q}
≤ 2 log(4k/5) − 4 log(4k/5)`. ∎

## 5. Counting with [GT]

Write `x = 4r − 1` (prime), `y' = q`. Then

- `S_1 := Σ_q |E_q| = #{(x, q) : q, x, x+4q prime; q ∈ (4k/9, 4k/5], q mod M ∈ RQ;
  x > 4k/5, x + 4q ≤ 4k; x, x+4q mod M ∈ R1}`;
- `S_2 := Σ_q |E_q|^2`: pairs `(x, x')` with the same `q`;
- `deg(v) := Σ_q #{e ∈ E_q : v ∈ e} = d_+(v) + d_−(v)`, `d_±(v) = #{q ∈ Q : v ± q ∈ V}`;
  `S_3 := Σ_{v∈V} deg(v)^2 = Σ_v (d_+^2 + 2 d_+ d_− + d_−^2)`.

**Lemma 5.1.** As `k → ∞` (fixed `ℓ`):
`S_1 = (s_1+o(1)) k^2/log^3 k`, `S_2 = (s_2+o(1)) k^3/log^5 k`, `S_3 = (s_3+o(1)) k^3/log^5 k`, where
`s_1 = 8 P_1 C_2 V_1`, `s_2 = 32 P_2 C_2^2 V_2`, `s_3 = 32 C_2^2 (P_{++}V_{++} + 2P_{+−}V_{+−} + P_{−−}V_{−−})`,
`C_2 = ∏_{p>2}(1 − (p−1)^{−2})`, and (with `u = q/k`, `ξ = x/k`):
`V_1 = ∫_{4/9}^{4/5} (16/5 − 4u)_+ du`, `V_2 = ∫_{4/9}^{4/5} (16/5 − 4u)_+^2 du`,
`V_{±±'} = ∫_{4/5}^{4} λ_±(ξ) λ_{±'}(ξ) dξ`, `λ_+(ξ) = |{u ∈ (4/9, 4/5] : ξ + 4u ≤ 4}|`,
`λ_−(ξ) = |{u ∈ (4/9, 4/5] : ξ − 4u > 4/5}|`;
`P_1 = Pr(x ∈ R1, q ∈ RQ, x+4q ∈ R1)` for uniform `(x, q) ∈ (Z/M)^2`; `P_2 = Pr(q ∈ RQ;
x, x', x+4q, x'+4q ∈ R1)`; `P_{±±'} = Pr(x ∈ R1; q, q' ∈ RQ; x ± 4q, x ±' 4q' ∈ R1)`.

*Proof.* Each count is a sum over residue tuples `c` mod `M` of counts of `n ∈ Z^d` in a convex
body with all forms prime, after the substitution `(variables) = M n + c`. The forms are:
`S_1`: `(q, x, x+4q)`; `S_2`: `(q, x, x+4q, x', x'+4q)`; `S_3`: `(x, q, q', x ± 4q, x ±' 4q')`.
Complexity 1: for `S_1`, every form is outside the span of each single other form. For
`S_2`, isolate `x+4q` by `{x, x'}`, `{q, x'+4q}`; `q` by `{x, x'}`, `{x+4q, x'+4q}`; `x` by
`{q, x'}`, `{x+4q, x'+4q}`; symmetric for `x', x'+4q`. For `S_3`, isolate `x` by
`{q, x ±' 4q'}`, `{q', x ± 4q}`; `q` by `{x, q'}`, `{x ± 4q, x ±' 4q'}`; `x ± 4q` by `{x, q'}`,
`{q, x ±' 4q'}`; symmetric for `q'`, `x ±' 4q'`. (Each claim is a 2×3 or 3×3 linear-algebra
check.) After substitution, the constants `c` make every form odd, so `β_2 = 2^t` per class;
for odd `p`, `β_p = (p/(p−1))^t · Pr(all forms ≢ 0 mod p)` equals `1 − (p−1)^{−2}` for `S_1`
and `(1 − (p−1)^{−2})^2` for the five-form systems (given the non-free variables, each
remaining variable avoids two residues). Summing over `c` multiplies by the class
proportion `P_•`; `β_∞` is the volume, `k^d V_•`. All forms take values in `[k/2, 4k]` on the
bodies, so `Λ = log k + O(1)` on primes; prime powers and the diagonal terms
(`x = x'`, `q = q'`), which are `O(k^{2+ε})`, are negligible. ∎

## 6. The matching

**Lemma 6.1.** Let `E_q` (`q ∈ Q`) be families of 2-subsets of a finite set `V`. For every
`λ > 0` there are `M* ⊆ Q` and pairwise disjoint `e_q ∈ E_q` (`q ∈ M*`) with
`|M*| ≥ λ Σ_q |E_q| − (λ^2/4) Σ_q |E_q|^2 − (λ^2/2) Σ_v deg(v)^2`.

*Proof.* Independently, make each `q` active with probability `π_q = min(1, λ|E_q|)`, and let
an active `q` pick `e_q ∈ E_q` uniformly. Since `min(1, z) ≥ z − z^2/4` for `z ≥ 0`,
`E[#active] ≥ λΣ|E_q| − (λ^2/4)Σ|E_q|^2`. For each `v`,
`Pr(v ∈ e_q) = π_q deg_q(v)/|E_q| ≤ λ deg_q(v)`, so by independence the expected number of
unordered pairs of active `q ≠ q'` with `e_q ∩ e_{q'} ≠ ∅` is at most
`Σ_v Σ_{q<q'} Pr(v∈e_q)Pr(v∈e_{q'}) ≤ (λ^2/2) Σ_v deg(v)^2`. Deleting one member of each such
pair leaves a disjoint family; take an outcome at least the expectation. ∎

With `λ = θ log^2 k / k` and Lemma 5.1, `|M*| ≥ (θ s_1 − θ^2 (s_2 + 2 s_3)/4 − o(1)) k/log k`;
`θ = 2s_1/(s_2 + 2s_3)` gives

`|M*| ≥ (μ_ℓ − o(1)) k/log k`, `μ_ℓ = s_1^2/(s_2 + 2s_3)
= 2P_1^2V_1^2 / (P_2V_2 + 2P_{++}V_{++} + 4P_{+−}V_{+−} + 2P_{−−}V_{−−})`. (6.3)

`C_2` cancels. `pairing_constants.py` computes the `P_•` exactly mod `2^{ℓ+2}` and the
`V_•` by quadrature: `ℓ = 12`: `s_1 = 0.005216`, `s_2 = 0.000817`, `s_3 = 0.000322`,
`μ_12 = 0.018616`. Restricting the range of `q` does not increase `μ` (grid search).

## 7. Proof of Theorem 1

Take `P(Y) = P_1`, `a(Y) = y` from Lemma 4.1 with `k = ⌊Y⌋` and the `M*` of §6. By (3.1)
and Lemma 4.1, `log P(Y) ≤ 2(κ_ℓ − μ_ℓ + ε)Y` for large `Y` (the primes `≤ δY` contribute
`O(δY)` as in [KK, proof of Thm 1], since `p^{β(p)+1} ≤ 16Y^2`). Put
`Φ(Y) = exp(2(κ_ℓ − μ_ℓ + 2ε)Y)`. The hypotheses of [KK, Prop. 1] hold by Lemma 4.1, and those
of [KK, Thm 2] hold exactly as for [DE] (same small primes, same exponent bound). Hence
`g(X) ≥ Φ^{−1}(X^{2−ε}) = (2−ε) log X / (2(κ_ℓ − μ_ℓ + 2ε))`, and `ε → 0` gives
`g(X) ≥ (1/(κ_ℓ − μ_ℓ) − o(1)) log X`. With `ℓ = 12`, `1/(1.151733 − 0.018616) = 0.88252`. Since
`g(X) ≥ c log X` for all large `X` gives gaps `n_{i+1} − n_i ≥ (c − o(1)) log n_{i+1}`
infinitely often, and `log n_{i+1} = log n_i + o(1)`, Theorem 1 follows. ∎

## 8. Checks and remarks

- **Finite check (`finite_check.py`, EMPIRICALLY VERIFIED).** For `k = 10^5` and `3·10^5`,
  `ℓ = 12`: the exact-needed prime set covers every `j ≤ k`; a greedy random matching pairs
  394 of 403 (resp. 1068 of 1083) free primes; the modified congruence system again
  covers every `j ≤ k` (checked directly from the congruences, 0 uncovered). Normalised cost
  `Σ log p / k`: 1.1525 → 1.0997 (resp. 1.1490 → 1.0973), i.e. ratios 0.909 and 0.911 at
  these `k`. This also tests the encodings of `A, R1, RQ`.
- **How far this pairing can go (HEURISTIC).** If almost all of `Q` were matched,
  `μ ≈ |Q| log k/k → (1/4)(4/5 − 4/9)/2 = 0.0444`, giving about `0.903`. Lemma 6.1 loses the
  rest. Free primes in `(4k/13, 2k/5)` (proportion 1/16) could take triples, which need the
  complexity-1 system `(q, x, x+4q, x+8q)`.
- **Obstruction to an unbounded constant (HEURISTIC).** A class mod `q ≈ k/t` meets `[1, k]` in
  an arithmetic progression of length `≈ t`; by the half-dimensional sieve (small primes
  `≡ 3 (mod 4)` in Richards' class, and the 2-adic block) at most `≈ c t/√log t` of its terms
  are uncovered, the same order as the natural load of `q`. So reassigning classes gains only a
  bounded factor, and `limsup (n_{i+1} − n_i)/log n_i = ∞` is not reached this way.

## Scripts (in this directory)

`densities.py` (exact `d_•`, `κ_ℓ`, 2-adic shift scan), `local2.py` (`P_1`, 2-adic factor
`β_2 = 1/32` in the limit), `pairing_constants.py` (`P_•`, `V_•`, `μ_ℓ`), `finite_check.py`.
Run with `uv run --script <file> <args>`.
