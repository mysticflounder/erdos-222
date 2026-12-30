/-
Copyright (c) 2026 Adam McKenna. Released under the MIT license; see the file LICENSE.
Authors: Adam McKenna; written by an AI agent (Claude Opus 5.5, Anthropic)
-/
import Mathlib

/-!
# Erdős problem 222: comparator challenge module

This file imports Mathlib only. It restates every definition that the headline theorems need and
states the theorems with `sorry`. To see what is claimed, read this file; no project definition has
to be trusted. `Solution.lean` in this directory proves the same statements, and
leanprover/comparator checks that definitions and statements agree in the two modules.

The definitions `TwoSquares`, `Inert`, `Gap`, `EmptyInterior`, `realPairs`, `maxGapReal`,
`longPairs`, `logThree`, `fullScale`, `LinearCover` and `oddNorms` have the same bodies as
W. Chen's (github.com/mengxing2514/exact-gaps-lean, commit `29110cb`), where they live in the
namespaces `ExactGaps`, `ExactGaps.Fast` and `ExactGaps.Fixed`.

Every theorem except `landauK_lt` takes Landau's theorem `LandauRamanujan` as a hypothesis.
No other unproved input is used: the prime number theorem for primes `≡ 3 (mod 4)` is mathlib's
`Nat.tendsto_card_prime_modEq_mul_log_div_atTop`, and Chen's covering theorems are proved in his
project.
-/

noncomputable section

namespace Headline

open Filter Finset

/-! ## Sums of two squares and gaps (W. Chen's definitions, restated) -/

/-- `n` is a sum of two squares of natural numbers. -/
def TwoSquares (n : ℕ) : Prop := ∃ x y : ℕ, n = x ^ 2 + y ^ 2

/-- An inert prime: a prime `p ≡ 3 (mod 4)`. -/
def Inert (p : ℕ) : Prop := p.Prime ∧ p % 4 = 3

/-- `a < b` are consecutive sums of two squares. -/
def Gap (a b : ℕ) : Prop :=
  a < b ∧ TwoSquares a ∧ TwoSquares b ∧ ∀ m : ℕ, a < m → m < b → ¬TwoSquares m

/-- No `n - s` with `1 ≤ s < d` is a sum of two squares: `(n - d, n) ∩ B = ∅`. -/
def EmptyInterior (n d : ℕ) : Prop := ∀ s ∈ Ico 1 d, ¬TwoSquares (n - s)

/-- The consecutive pairs `(a, b)` of sums of two squares with `X/2 < a` and `b < X`. -/
def realPairs (X : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((range (⌊X⌋₊ + 1)) ×ˢ (range (⌊X⌋₊ + 1))).filter fun p =>
    X / 2 < (p.1 : ℝ) ∧ (p.2 : ℝ) < X ∧ Gap p.1 p.2

/-- `G(X)`: the largest gap between consecutive sums of two squares in `(X/2, X)`. -/
def maxGapReal (X : ℝ) : ℕ := (realPairs X).sup fun p => p.2 - p.1

/-- The consecutive pairs in `(X/2, X)` whose difference exceeds `T`. -/
def longPairs (X T : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact (realPairs X).filter fun p => T < (p.2 : ℝ) - (p.1 : ℝ)

/-- `log₃ x = log log log x`. -/
def logThree (x : ℝ) : ℝ := Real.log (Real.log (Real.log x))

/-- `F(X) = log X · log₃X / √(log₄X)`. -/
def fullScale (X : ℝ) : ℝ :=
  Real.log X * logThree X / Real.sqrt (Real.log (logThree X))

/-- W. Chen's covering statement `ExactGaps.Fast.LinearCover c` (Cover(c) of `proof.md` §A):
for all large `X`, every `y`, every odd `M` with `log M ≤ (log X)/8` and every finite `S` of
positive integers `≤ c · log₃X · log X` with `|S| · log log X ≤ c · log₃X · log X`, there is
`n` with `2X/3 + y < n < 3X/4 + y`, `4n ≡ 1 (mod M)` and, for each `t ∈ S`, an inert prime `q`
with `q ∣ n - t` and `q² ∤ n - t`. -/
def LinearCover (c : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ y M : ℕ, Odd M → Real.log M ≤ Real.log X / 8 →
    ∀ S : Finset ℕ, (∀ t ∈ S, 0 < t ∧ (t : ℝ) ≤ c * logThree X * Real.log X) →
      (S.card : ℝ) * Real.log (Real.log X) ≤ c * logThree X * Real.log X →
      ∃ n : ℕ, 2 * X + 3 * y < 3 * n ∧ 4 * n < 3 * X + 4 * y ∧ 4 * n ≡ 1 [MOD M] ∧
        ∀ t ∈ S, ∃ q, Inert q ∧ q ∣ n - t ∧ ¬q ^ 2 ∣ n - t

/-- The odd sums of two squares in `(0, N]`. -/
def oddNorms (N : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 N).filter fun n => Odd n ∧ TwoSquares n

/-- The survivors of `proof.md` §D.1: the `s` with `1 ≤ s < d` such that every inert prime
`p ≤ z` divides `4s - 1` to an even order. -/
noncomputable def survivors (z d : ℕ) : Finset ℕ := by
  classical
  exact (Ico 1 d).filter fun s => ∀ p : ℕ, Inert p → p ≤ z → Even ((4 * s - 1).factorization p)

/-! ## The Landau–Ramanujan constant and Landau's theorem -/

/-- The Landau–Ramanujan constant `K = 2^{-1/2} ∏_{p ≡ 3 mod 4} (1 - p^{-2})^{-1/2}`, with the
product over the primes `p ≡ 3 (mod 4)` written as `exp (-(1/2) ∑ log (1 - p^{-2}))`. -/
noncomputable def landauK : ℝ :=
  (Real.sqrt 2)⁻¹ *
    Real.exp (-(1 / 2) * ∑' p : {p : ℕ // p.Prime ∧ p % 4 = 3}, Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 2))

/-- The number `B(x)` of integers `1 ≤ n ≤ x` that are sums of two squares. -/
noncomputable def countB (x : ℝ) : ℕ :=
  #{n ∈ Ioc 0 ⌊x⌋₊ | ∃ a b : ℕ, n = a ^ 2 + b ^ 2}

/-- **Landau's theorem** (E. Landau, Arch. Math. Phys. (3) 13 (1908), 305–312; see also
G. H. Hardy, *Ramanujan*, Cambridge 1940, Lecture IV): `B(x) · √(log x) / x → K`. Not in
mathlib; every headline theorem except `landauK_lt` assumes it. -/
def LandauRamanujan : Prop :=
  Tendsto (fun x : ℝ => (countB x : ℝ) * Real.sqrt (Real.log x) / x) atTop (nhds landauK)

/-! ## Headline theorems -/

/-- The Landau–Ramanujan constant satisfies `K < 0.76423` (unconditional). -/
theorem landauK_lt : landauK < 76423 / 100000 := sorry

/-- **Lemma A.1, upper half** (conditional on Landau's theorem): for every `η > 0` and all large
`V`, `∑_{v ≤ V, v odd, v ∈ B} 1/v ≤ (1 + η) K √(log V)`. -/
theorem harmonic_le (hL : LandauRamanujan) {η : ℝ} (hη : 0 < η) :
    ∃ V₀ : ℕ, ∀ V : ℕ, V₀ ≤ V →
      ∑ v ∈ oddNorms V, 1 / (v : ℝ) ≤ (1 + η) * landauK * Real.sqrt (Real.log V) :=
  sorry

/-- **Lemma A.2** (conditional on Landau's theorem): for every `η > 0` there are `z₀`, `k₀` such
that for all `z ≥ z₀` and `d` with `d/z ≥ k₀` and `4d < z²`,
`|S| ≤ (1 + η) · 2K · d · √(log (4d/z)) / log z`. -/
theorem survivor_upper (hL : LandauRamanujan) {η : ℝ} (hη : 0 < η) :
    ∃ z₀ k₀ : ℝ, ∀ z d : ℕ, z₀ ≤ z → k₀ * z ≤ d → 4 * d < z ^ 2 →
      (#(survivors z d) : ℝ) ≤
        (1 + η) * (2 * landauK) * d * Real.sqrt (Real.log (4 * (d / z : ℝ))) / Real.log z :=
  sorry

/-- **Theorem A** (`proof.md` §A.4; conditional on Landau's theorem): if `Cover(c)` holds with
`c > 0`, then for every `η > 0` and all large `X`, every interval `[y, y + X)` contains `n, d`
with `y + d ≤ n`, `(n - d, n) ∩ B = ∅` and `d ≥ (1 - η) · (c / (2K)) · F(X)`. -/
theorem reduction (hL : LandauRamanujan) {c : ℝ} (hc : 0 < c) (hcov : LinearCover c)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ y : ℕ, ∃ n d : ℕ, y + d ≤ n ∧ n < y + X ∧
      (1 - η) * (c / (2 * landauK)) * fullScale X ≤ d ∧ EmptyInterior n d :=
  sorry

/-- Uniform windows (conditional on Landau's theorem): for all large `Y` and every `y`,
`[y, y + Y)` contains `n, d` with `y + d ≤ n`, `0 < d`, `d > F(Y)/25426.9` and
`(n - d, n) ∩ B = ∅`. -/
theorem windows_sharp (hL : LandauRamanujan) :
    ∀ᶠ Y : ℕ in atTop, ∀ y : ℕ, ∃ n d : ℕ, y + d ≤ n ∧ n < y + Y ∧ 0 < d ∧
      (1 / 254269 * 10 : ℝ) * fullScale Y < d ∧ EmptyInterior n d :=
  sorry

/-- **Theorem B**, count (conditional on Landau's theorem): for each `0 < ε ≤ 1` and all large
`X`, at least `X^{1-ε}` distinct consecutive pairs of sums of two squares in `(X/2, X)` differ by
more than `ε · F(X) / 25427`. -/
theorem many_pairs (hL : LandauRamanujan) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ X : ℝ in atTop, X ^ (1 - ε) ≤ (#(longPairs X (ε * fullScale X / 25427)) : ℝ) :=
  sorry

/-- **Theorem B** (conditional on Landau's theorem): for all large `X`,
`G(X) > F(X) / 25427`. -/
theorem max_gap (hL : LandauRamanujan) :
    ∀ᶠ X : ℝ in atTop, fullScale X / 25427 < (maxGapReal X : ℝ) :=
  sorry

end Headline

end
