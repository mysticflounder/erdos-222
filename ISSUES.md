# Open items of the Lean formalization

The Lean project (`Erdos222Sharp/`, comparator group `comparator/Headline/`) proves Lemma A.1
(upper half), Lemma A.2, Theorem A (§A.4) and Theorem B of [`proof.md`](proof.md), each
conditional on Landau's theorem (`LandauRamanujan`), and the bound `K < 0.76423` for the
Landau–Ramanujan constant unconditionally. The items below are not formalized. None of them is
used by Theorem B.

No gap or error in the informal proof of Lemmas A.1, A.2, §A.4 or Theorem B was found during the
formalization.

## 1. Theorem C (conditional gap exponent below 1/4): not formalized

Theorem C is not in the comparator headline and has no Lean proof. A faithful statement would be
the following (a draft; it has not been compiled)

```lean
/-- `r₂(m)`: the number of `(a, b) ∈ ℤ²` with `a² + b² = m`. -/
def r2 (m : ℕ) : ℕ := ((Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).filter
  fun p => p.1 ^ 2 + p.2 ^ 2 = m).card

/-- H(θ) of proof.md §C. -/
def H (θ : ℝ) : Prop :=
  ∀ ε > 0, ∃ C : ℝ, ∀ x Y Y' : ℝ, 2 ≤ x → 1 ≤ Y → Y < Y' → Y' ≤ 2 * Y → 2 * Y ≤ x →
    ‖∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y'⌋₊, (r2 m : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * Real.sqrt (m * x))‖ ≤ C * x ^ ε * Y ^ θ

theorem theoremC {θ : ℝ} (hH : H θ) (h1 : 1 / 2 ≤ θ) (h2 : θ < 3 / 4)
    {α' : ℝ} (hα : (2 * θ - 1) / (4 * θ - 1) < α') :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ m : ℕ, n < m ∧ (m : ℝ) < n + (n : ℝ) ^ α' ∧
      ∃ a b : ℕ, m = a ^ 2 + b ^ 2
```

What a proof needs, beyond H(θ) (which is a hypothesis of the theorem):

1. Poisson summation on ℤ² for a smooth compactly supported function on ℝ². Mathlib has the
   one-dimensional `Real.tsum_eq_tsum_fourierIntegral`; a two-dimensional version (or a
   reduction to iterated one-dimensional sums with the needed decay) is not in mathlib.
2. The Fourier transform of a radial function on ℝ² as a Hankel transform with kernel `J₀`, and
   Hankel's representation `J₀(z) = Re[(2/(πz))^{1/2} e^{-iπ/4} ω(z) e^{iz}]` with
   `ω^{(j)}(z) ≪_j z^{-j}` for `z ≥ 1` (Watson, *A Treatise on the Theory of Bessel
   Functions*, §7.2). Mathlib has no Bessel functions. Both would enter as named hypotheses with
   these citations.
3. The analysis of §C(i)–(iii): `j`-fold integration by parts with the amplitude bounds
   `A^{(i)} ≪_i (mn)^{-1/4}`, the divisor-type bound `r₂(m) ≪_ε m^ε`, partial summation of the
   `m`-sum against H(θ) with a total-variation bound for `a_u`, the dyadic decomposition, and
   the exponent bookkeeping `-1/4 + (1 - 2α')(θ - 1/4) < 0`.

Items 1–2 are published theorems that are not in mathlib; item 3 is new formal work of several
thousand lines. It was not attempted in this session.

## 2. Lemma A.3 (matching lower bound): not formalized

Not used by Theorem B. Its statement needs the lower half of Lemma A.1 and the prime number
theorem for primes ≡ 3 (mod 4) (in mathlib). The referee's off-by-one remark
(`qv < 4d - 1`, i.e. `q ≤ (4d - 5)/v`) is already in `proof.md`.

## 3. Lemma A.1, lower half: not formalized

Only the upper bound `∑ 1/v ≤ (1 + η) K √(log V)` (`Erdos222Sharp.harmonic_le`) is formalized;
it is the half that Lemma A.2 and Theorem B use.

## 4. The "General form" remark after §A.4: not formalized

The Lean reduction (`Erdos222Sharp.reduction`) is the statement of §A.4 for Chen's
`LinearCover c`. The version for a general capacity `t(X) = L^{1+o(1)}` is not formalized.

## 5. §D and the variant constant F(X)/25984: not formalized

§D is labelled HEURISTIC. The remark that `linear_cover_numeric` (c = 1/17000) alone gives
F(X)/25984 is not formalized; Theorem B uses `sharp_linear` with c = 1/16635.55 instead.

## Notes on the formal statements

* Lemma A.2 is stated without the hypothesis `log k = o(log z)`; its upper bound does not use it,
  so the Lean statement is stronger than the informal one. The hypotheses `z ≥ z₀`, `d/z ≥ k₀`
  and `4d < z²` are kept.
* The library is named `Erdos222Sharp` (not `Erdos222`) because Chen's package, a dependency,
  already owns the module names `Erdos222` and `Erdos222.*`.
* The reduction uses Chen's Richards modulus `ExactGaps.modulus z` with `z = ⌊log X / 512⌋`
  instead of the modulus and cutoff of §A.4. As `proof.md` says, `z` does not enter the leading
  constant.
