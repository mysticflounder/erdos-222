/-
Copyright (c) 2026 Adam McKenna. Released under the MIT license; see the file LICENSE.
Authors: Adam McKenna; written by an AI agent (Claude Opus 5.5, Anthropic)
-/
import Mathlib

/-!
# The Landau–Ramanujan constant and an upper bound for it

`landauK` is the Landau–Ramanujan constant
`K = 2^{-1/2} ∏_{p ≡ 3 (mod 4)} (1 - p^{-2})^{-1/2} = 0.764223653…`,
written with the logarithm of the Euler product. `LandauRamanujan` is Landau's theorem (1908):
the number `B(x)` of positive integers `n ≤ x` that are sums of two squares satisfies
`B(x) ~ K x / √(log x)`. It is not in mathlib and enters the project as a hypothesis.

The bound `landauK_lt : landauK < 0.76423` is proved here: the Euler product over the primes
`p ≡ 3 (mod 4)` below `80000` is bounded by a fixed-point computation that the kernel checks
(`decide +kernel`), and the remaining primes contribute at most
`1/79999` to the logarithm.
-/

namespace Erdos222Sharp

open Real Finset

/-- The Landau–Ramanujan constant `K = 2^{-1/2} ∏_{p ≡ 3 mod 4} (1 - p^{-2})^{-1/2}`. The product
over the primes `p ≡ 3 (mod 4)` is written as `exp (-(1/2) ∑ log (1 - p^{-2}))`; the series
converges absolutely (`summable_inertLog`). -/
noncomputable def landauK : ℝ :=
  (Real.sqrt 2)⁻¹ *
    Real.exp (-(1 / 2) * ∑' p : {p : ℕ // p.Prime ∧ p % 4 = 3}, Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 2))

/-- The number `B(x)` of integers `1 ≤ n ≤ x` that are sums of two squares of natural numbers. -/
noncomputable def countB (x : ℝ) : ℕ :=
  #{n ∈ Ioc 0 ⌊x⌋₊ | ∃ a b : ℕ, n = a ^ 2 + b ^ 2}

/-- **Landau's theorem** (E. Landau, "Über die Einteilung der positiven ganzen Zahlen in vier
Klassen nach der Mindestzahl der zu ihrer additiven Zusammensetzung erforderlichen Quadrate",
Arch. Math. Phys. (3) 13 (1908), 305–312; see also G. H. Hardy, *Ramanujan*, Cambridge 1940,
Lecture IV): `B(x) · √(log x) / x → K` as `x → ∞`, where `B(x)` counts the integers `1 ≤ n ≤ x`
that are sums of two squares and `K` is the Landau–Ramanujan constant `landauK`. -/
def LandauRamanujan : Prop :=
  Filter.Tendsto (fun x : ℝ => (countB x : ℝ) * Real.sqrt (Real.log x) / x) Filter.atTop
    (nhds landauK)

/-! ## Kernel-checked fixed-point bound for the finite Euler product -/

/-- Trial division by `d, d+2, d+4, …` while `d² ≤ n`, with `f` steps of fuel. It returns
`false` only when it has found a divisor `d` of `n` with `d² ≤ n`. -/
def trial (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f + 1 => if n < d * d then true else if n % d = 0 then false else trial n (d + 2) f

/-- Candidates for primes `≡ 3 (mod 4)`. Every such prime is a candidate (`cand_of_prime`). -/
def cand (m : ℕ) : Bool := m % 4 == 3 && trial m 3 200

/-- One step: multiply by `m² / (m² - 1)` with upward rounding when `m` is a candidate. -/
def step (u m : ℕ) : ℕ := if cand m then (u * m ^ 2 + (m ^ 2 - 2)) / (m ^ 2 - 1) else u

/-- Iterate `step` over `m = a, a+1, …, a+len-1`. -/
def run (a len u : ℕ) : ℕ := (List.range' a len).foldl step u

theorem trial_of_prime {n : ℕ} (hn : n.Prime) : ∀ f d : ℕ, 2 ≤ d → trial n d f = true := by
  intro f
  induction f with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    simp only [trial]
    by_cases h1 : n < d * d
    · simp [h1]
    · have h2 : ¬ n % d = 0 := by
        intro h
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h
        rcases hn.eq_one_or_self_of_dvd d hdvd with h3 | h3
        · omega
        · subst h3
          exact h1 (by nlinarith)
      simp only [h1, h2, ite_false]
      exact ih (d + 2) (by omega)

theorem cand_of_prime {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 3) : cand p = true := by
  simp [cand, h4, trial_of_prime hp 200 3 (by norm_num)]

theorem three_le_of_cand {m : ℕ} (h : cand m = true) : 3 ≤ m := by
  simp only [cand, Bool.and_eq_true, beq_iff_eq] at h
  omega

/-- The Euler factor `m² / (m² - 1)`. -/
noncomputable def ratio (m : ℕ) : ℝ := (m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1)

theorem ratio_pos {m : ℕ} (hm : 2 ≤ m) : 0 < ratio m := by
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  unfold ratio
  apply div_pos (by positivity)
  nlinarith

theorem step_ge (u m : ℕ) :
    (u : ℝ) * (if cand m then ratio m else 1) ≤ step u m := by
  unfold step
  split_ifs with hc
  · have h3 := three_le_of_cand hc
    set D := m ^ 2 - 1 with hD
    have hD1 : 1 ≤ D := by
      have : 9 ≤ m ^ 2 := by nlinarith
      omega
    have hsub : m ^ 2 - 2 = D - 1 := by omega
    rw [hsub]
    set q := (u * m ^ 2 + (D - 1)) / D with hq
    have hlt := Nat.lt_div_mul_add (a := u * m ^ 2 + (D - 1)) (b := D) (by omega)
    rw [← hq] at hlt
    have hle : u * m ^ 2 ≤ q * D := by omega
    have hDr : (D : ℝ) = (m : ℝ) ^ 2 - 1 := by
      rw [hD, Nat.cast_sub (by nlinarith), Nat.cast_pow, Nat.cast_one]
    have hDpos : (0 : ℝ) < (m : ℝ) ^ 2 - 1 := by rw [← hDr]; exact_mod_cast hD1
    have hle' : (u : ℝ) * (m : ℝ) ^ 2 ≤ (q : ℝ) * ((m : ℝ) ^ 2 - 1) := by
      rw [← hDr]; exact_mod_cast hle
    unfold ratio
    rw [← mul_div_assoc, div_le_iff₀ hDpos]
    exact hle'
  · simp

theorem run_ge (len : ℕ) : ∀ a u : ℕ,
    (u : ℝ) * ∏ m ∈ Ico a (a + len), (if cand m then ratio m else 1) ≤ run a len u := by
  induction len with
  | zero => intro a u; simp [run]
  | succ len ih =>
    intro a u
    have hsplit : ∏ m ∈ Ico a (a + (len + 1)), (if cand m then ratio m else 1) =
        (if cand a then ratio a else 1) *
          ∏ m ∈ Ico (a + 1) ((a + 1) + len), (if cand m then ratio m else 1) := by
      rw [show a + (len + 1) = (a + 1) + len by omega, prod_eq_prod_Ico_succ_bot (by omega)]
    have hnn : 0 ≤ ∏ m ∈ Ico (a + 1) ((a + 1) + len), (if cand m then ratio m else 1) := by
      apply prod_nonneg
      intro m _
      split_ifs with hc
      · exact (ratio_pos (by have := three_le_of_cand hc; omega)).le
      · exact zero_le_one
    have hrun : run a (len + 1) u = run (a + 1) len (step u a) := by
      simp [run, List.range'_succ]
    rw [hsplit, hrun, ← mul_assoc]
    calc _ ≤ (step u a : ℝ) *
          ∏ m ∈ Ico (a + 1) ((a + 1) + len), (if cand m then ratio m else 1) :=
          mul_le_mul_of_nonneg_right (step_ge u a) hnn
      _ ≤ _ := ih (a + 1) (step u a)

theorem run_split (a l₁ l₂ n a' : ℕ) {u : ℕ} (h₁ : l₁ + l₂ = n) (h₂ : a + l₁ = a') :
    run a n u = run a' l₂ (run a l₁ u) := by
  subst h₁ h₂
  simp only [run]
  rw [← List.range'_append_1, List.foldl_append]

set_option maxRecDepth 100000 in
theorem chunk0 : run 0 2000 1000000000000000 = 1168041396550306 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk1 : run 2000 2000 1168041396550306 = 1168059725509325 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk2 : run 4000 2000 1168059725509325 = 1168065525815061 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3 : run 6000 2000 1168065525815061 = 1168068178762431 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4 : run 8000 2000 1168068178762431 = 1168069806396208 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk5 : run 10000 2000 1168069806396208 = 1168070888683499 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk6 : run 12000 2000 1168070888683499 = 1168071602463369 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk7 : run 14000 2000 1168071602463369 = 1168072162627496 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk8 : run 16000 2000 1168072162627496 = 1168072586412099 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk9 : run 18000 2000 1168072586412099 = 1168072877638323 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk10 : run 20000 2000 1168072877638323 = 1168073153767750 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk11 : run 22000 2000 1168073153767750 = 1168073376199971 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk12 : run 24000 2000 1168073376199971 = 1168073555922622 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk13 : run 26000 2000 1168073555922622 = 1168073709423852 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk14 : run 28000 2000 1168073709423852 = 1168073850198644 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk15 : run 30000 2000 1168073850198644 = 1168073963331733 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk16 : run 32000 2000 1168073963331733 = 1168074071985228 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk17 : run 34000 2000 1168074071985228 = 1168074167454083 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk18 : run 36000 2000 1168074167454083 = 1168074247596401 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk19 : run 38000 2000 1168074247596401 = 1168074321128132 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk20 : run 40000 2000 1168074321128132 = 1168074388463644 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk21 : run 42000 2000 1168074388463644 = 1168074445499614 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk22 : run 44000 2000 1168074445499614 = 1168074496941953 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk23 : run 46000 2000 1168074496941953 = 1168074546177522 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk24 : run 48000 2000 1168074546177522 = 1168074593270263 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk25 : run 50000 2000 1168074593270263 = 1168074635958757 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk26 : run 52000 2000 1168074635958757 = 1168074670827359 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk27 : run 54000 2000 1168074670827359 = 1168074704797606 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk28 : run 56000 2000 1168074704797606 = 1168074738969569 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk29 : run 58000 2000 1168074738969569 = 1168074770190067 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk30 : run 60000 2000 1168074770190067 = 1168074797124521 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk31 : run 62000 2000 1168074797124521 = 1168074824532264 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk32 : run 64000 2000 1168074824532264 = 1168074849943858 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk33 : run 66000 2000 1168074849943858 = 1168074873027402 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk34 : run 68000 2000 1168074873027402 = 1168074894398559 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk35 : run 70000 2000 1168074894398559 = 1168074915944760 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk36 : run 72000 2000 1168074915944760 = 1168074935226478 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk37 : run 74000 2000 1168074935226478 = 1168074953097682 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk38 : run 76000 2000 1168074953097682 = 1168074972212274 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk39 : run 78000 2000 1168074972212274 = 1168074987928091 := by
  decide +kernel

theorem run_full : run 0 80000 1000000000000000 = 1168074987928091 := by
  rw [run_split 0 2000 78000 80000 2000 rfl rfl, chunk0,
    run_split 2000 2000 76000 78000 4000 rfl rfl, chunk1,
    run_split 4000 2000 74000 76000 6000 rfl rfl, chunk2,
    run_split 6000 2000 72000 74000 8000 rfl rfl, chunk3,
    run_split 8000 2000 70000 72000 10000 rfl rfl, chunk4,
    run_split 10000 2000 68000 70000 12000 rfl rfl, chunk5,
    run_split 12000 2000 66000 68000 14000 rfl rfl, chunk6,
    run_split 14000 2000 64000 66000 16000 rfl rfl, chunk7,
    run_split 16000 2000 62000 64000 18000 rfl rfl, chunk8,
    run_split 18000 2000 60000 62000 20000 rfl rfl, chunk9,
    run_split 20000 2000 58000 60000 22000 rfl rfl, chunk10,
    run_split 22000 2000 56000 58000 24000 rfl rfl, chunk11,
    run_split 24000 2000 54000 56000 26000 rfl rfl, chunk12,
    run_split 26000 2000 52000 54000 28000 rfl rfl, chunk13,
    run_split 28000 2000 50000 52000 30000 rfl rfl, chunk14,
    run_split 30000 2000 48000 50000 32000 rfl rfl, chunk15,
    run_split 32000 2000 46000 48000 34000 rfl rfl, chunk16,
    run_split 34000 2000 44000 46000 36000 rfl rfl, chunk17,
    run_split 36000 2000 42000 44000 38000 rfl rfl, chunk18,
    run_split 38000 2000 40000 42000 40000 rfl rfl, chunk19,
    run_split 40000 2000 38000 40000 42000 rfl rfl, chunk20,
    run_split 42000 2000 36000 38000 44000 rfl rfl, chunk21,
    run_split 44000 2000 34000 36000 46000 rfl rfl, chunk22,
    run_split 46000 2000 32000 34000 48000 rfl rfl, chunk23,
    run_split 48000 2000 30000 32000 50000 rfl rfl, chunk24,
    run_split 50000 2000 28000 30000 52000 rfl rfl, chunk25,
    run_split 52000 2000 26000 28000 54000 rfl rfl, chunk26,
    run_split 54000 2000 24000 26000 56000 rfl rfl, chunk27,
    run_split 56000 2000 22000 24000 58000 rfl rfl, chunk28,
    run_split 58000 2000 20000 22000 60000 rfl rfl, chunk29,
    run_split 60000 2000 18000 20000 62000 rfl rfl, chunk30,
    run_split 62000 2000 16000 18000 64000 rfl rfl, chunk31,
    run_split 64000 2000 14000 16000 66000 rfl rfl, chunk32,
    run_split 66000 2000 12000 14000 68000 rfl rfl, chunk33,
    run_split 68000 2000 10000 12000 70000 rfl rfl, chunk34,
    run_split 70000 2000 8000 10000 72000 rfl rfl, chunk35,
    run_split 72000 2000 6000 8000 74000 rfl rfl, chunk36,
    run_split 74000 2000 4000 6000 76000 rfl rfl, chunk37,
    run_split 76000 2000 2000 4000 78000 rfl rfl, chunk38,
    chunk39]

/-! ## The infinite product -/

/-- The terms `-log (1 - n^{-2})` over the primes `n ≡ 3 (mod 4)`, and `0` elsewhere. -/
noncomputable def inertTerm (n : ℕ) : ℝ :=
  if n.Prime ∧ n % 4 = 3 then -Real.log (1 - 1 / (n : ℝ) ^ 2) else 0

theorem neglog_bounds {m : ℕ} (hm : 2 ≤ m) :
    0 ≤ -Real.log (1 - 1 / (m : ℝ) ^ 2) ∧
      -Real.log (1 - 1 / (m : ℝ) ^ 2) ≤ 1 / (((m : ℝ) - 1) * m) := by
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hpos : 0 < 1 - 1 / (m : ℝ) ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hle1 : 1 - 1 / (m : ℝ) ^ 2 ≤ 1 := by
    have : 0 ≤ 1 / (m : ℝ) ^ 2 := by positivity
    linarith
  refine ⟨neg_nonneg.mpr (Real.log_nonpos hpos.le hle1), ?_⟩
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have hne : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have heq : 1 - (1 - 1 / (m : ℝ) ^ 2)⁻¹ = -(1 / ((m : ℝ) ^ 2 - 1)) := by
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    rw [show 1 - 1 / (m : ℝ) ^ 2 = ((m : ℝ) ^ 2 - 1) / (m : ℝ) ^ 2 by field_simp, inv_div]
    field_simp
    ring
  rw [heq] at hlog
  have hd : 1 / ((m : ℝ) ^ 2 - 1) ≤ 1 / (((m : ℝ) - 1) * m) := by
    apply one_div_le_one_div_of_le
    · nlinarith
    · nlinarith
  linarith

theorem exp_neglog {m : ℕ} (hm : 2 ≤ m) :
    Real.exp (-Real.log (1 - 1 / (m : ℝ) ^ 2)) = ratio m := by
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hpos : 0 < 1 - 1 / (m : ℝ) ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  rw [Real.exp_neg, Real.exp_log hpos, ratio]
  have : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp

theorem inertTerm_nonneg (n : ℕ) : 0 ≤ inertTerm n := by
  unfold inertTerm
  split_ifs with h
  · exact (neglog_bounds h.1.two_le).1
  · exact le_rfl

theorem inertTerm_le (n : ℕ) : inertTerm n ≤ 1 / (((n : ℝ) - 1) * n) := by
  unfold inertTerm
  split_ifs with h
  · exact (neglog_bounds h.1.two_le).2
  · rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      apply div_nonneg zero_le_one
      nlinarith

theorem inertTerm_le_two (n : ℕ) : inertTerm n ≤ 2 * (1 / (n : ℝ) ^ 2) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : inertTerm n = 0 := by
      unfold inertTerm
      rw [ite_eq_right_iff.mpr]
      rintro ⟨hp, _⟩
      have := hp.two_le
      omega
    rw [this]; positivity
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    refine (inertTerm_le n).trans ?_
    rw [← mul_div_assoc, mul_one]
    rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith

theorem summable_inertTerm : Summable inertTerm :=
  Summable.of_nonneg_of_le inertTerm_nonneg inertTerm_le_two
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 2)

/-- The series in the definition of `landauK` converges absolutely. -/
theorem summable_inertLog :
    Summable fun p : {p : ℕ // p.Prime ∧ p % 4 = 3} =>
      Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 2) := by
  have h := (summable_inertTerm.neg).comp_injective
    (Subtype.val_injective (p := fun p : ℕ => p.Prime ∧ p % 4 = 3))
  refine h.congr fun p => ?_
  simp [inertTerm, p.2]

theorem tsum_inertLog :
    ∑' p : {p : ℕ // p.Prime ∧ p % 4 = 3}, Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ 2) =
      -∑' n, inertTerm n := by
  rw [← tsum_neg]
  have h := tsum_subtype {p : ℕ | p.Prime ∧ p % 4 = 3}
    (fun n : ℕ => Real.log (1 - 1 / (n : ℝ) ^ 2))
  refine h.trans (tsum_congr fun n => ?_)
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, inertTerm]
  split_ifs <;> simp

theorem tail_le {N : ℕ} (hN : 2 ≤ N) : ∑' n, inertTerm (n + N) ≤ 1 / ((N : ℝ) - 1) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  apply Real.tsum_le_of_sum_range_le (fun n => inertTerm_nonneg _)
  intro R
  let φ : ℕ → ℝ := fun i => 1 / ((i : ℝ) + N - 1)
  have hterm : ∀ i ∈ range R, inertTerm (i + N) ≤ φ i - φ (i + 1) := by
    intro i _
    refine (inertTerm_le (i + N)).trans (le_of_eq ?_)
    simp only [φ]
    push_cast
    have h1 : (i : ℝ) + N - 1 ≠ 0 := by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
    have h2 : (i : ℝ) + 1 + N - 1 ≠ 0 := by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
    have h3 : (i : ℝ) + N ≠ 0 := by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
    field_simp
    ring
  calc ∑ i ∈ range R, inertTerm (i + N) ≤ ∑ i ∈ range R, (φ i - φ (i + 1)) := sum_le_sum hterm
    _ = φ 0 - φ R := sum_range_sub' φ R
    _ ≤ φ 0 := by
        have : 0 ≤ φ R := by
          simp only [φ]
          apply div_nonneg zero_le_one
          have : (0 : ℝ) ≤ R := Nat.cast_nonneg R
          linarith
        linarith
    _ = 1 / ((N : ℝ) - 1) := by simp [φ]

theorem head_le :
    Real.exp (∑ n ∈ range 80000, inertTerm n) ≤ (1168074987928091 : ℝ) / 1000000000000000 := by
  have hsub : ∑ n ∈ range 80000, inertTerm n ≤
      ∑ n ∈ (range 80000).filter (fun m => cand m = true), -Real.log (1 - 1 / (n : ℝ) ^ 2) := by
    rw [sum_filter]
    apply sum_le_sum
    intro n _
    unfold inertTerm
    by_cases h : n.Prime ∧ n % 4 = 3
    · simp [h, cand_of_prime h.1 h.2]
    · simp only [h, ite_false]
      split_ifs with hc
      · exact (neglog_bounds (by have := three_le_of_cand hc; omega)).1
      · exact le_rfl
  have hexp : Real.exp (∑ n ∈ (range 80000).filter (fun m => cand m = true),
      -Real.log (1 - 1 / (n : ℝ) ^ 2)) =
      ∏ m ∈ Ico 0 (0 + 80000), (if cand m then ratio m else 1) := by
    rw [Real.exp_sum, ← prod_filter, zero_add, ← range_eq_Ico]
    apply prod_congr rfl
    intro m hm
    exact exp_neglog (by have := three_le_of_cand (mem_filter.mp hm).2; omega)
  have hrun := run_ge 80000 0 1000000000000000
  rw [run_full] at hrun
  rw [← hexp] at hrun
  calc Real.exp (∑ n ∈ range 80000, inertTerm n)
      ≤ Real.exp (∑ n ∈ (range 80000).filter (fun m => cand m = true),
          -Real.log (1 - 1 / (n : ℝ) ^ 2)) := Real.exp_le_exp.mpr hsub
    _ ≤ _ := by
        rw [le_div_iff₀ (by norm_num), mul_comm]
        exact_mod_cast hrun

theorem exp_le_inv_one_sub {t : ℝ} (ht : t < 1) : Real.exp t ≤ 1 / (1 - t) := by
  have h := Real.add_one_le_exp (-t)
  rw [Real.exp_neg] at h
  have hpos : 0 < 1 - t := by linarith
  rw [le_div_iff₀ hpos]
  have he := Real.exp_pos t
  calc Real.exp t * (1 - t) ≤ Real.exp t * (Real.exp t)⁻¹ :=
        mul_le_mul_of_nonneg_left (by linarith) he.le
    _ = 1 := mul_inv_cancel₀ he.ne'

theorem exp_tsum_lt : Real.exp (∑' n, inertTerm n) < 2 * (76423 / 100000 : ℝ) ^ 2 := by
  rw [← summable_inertTerm.sum_add_tsum_nat_add 80000, Real.exp_add]
  have h1 := head_le
  have h2 : Real.exp (∑' n, inertTerm (n + 80000)) ≤ 1 / (1 - 1 / ((80000 : ℕ) - 1 : ℝ)) :=
    (Real.exp_le_exp.mpr (tail_le (by norm_num))).trans
      (exp_le_inv_one_sub (by norm_num))
  calc _ ≤ (1168074987928091 : ℝ) / 1000000000000000 * (1 / (1 - 1 / ((80000 : ℕ) - 1 : ℝ))) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
    _ < _ := by norm_num

theorem landauK_pos : 0 < landauK := by
  unfold landauK
  have : 0 < Real.sqrt 2 := by positivity
  positivity

/-- `K < 0.76423` (the true value is `K = 0.7642236535…`). -/
theorem landauK_lt : landauK < 76423 / 100000 := by
  have hK : landauK = (Real.sqrt 2)⁻¹ * Real.exp ((1 / 2) * ∑' n, inertTerm n) := by
    rw [landauK, tsum_inertLog]
    ring_nf
  have hsq : landauK ^ 2 = (1 / 2) * Real.exp (∑' n, inertTerm n) := by
    rw [hK, mul_pow, inv_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hlt : landauK ^ 2 < (76423 / 100000 : ℝ) ^ 2 := by
    rw [hsq]
    linarith [exp_tsum_lt]
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hlt


theorem landauK_ge_half : 1 / 2 ≤ landauK := by
  have hK : landauK = (Real.sqrt 2)⁻¹ * Real.exp ((1 / 2) * ∑' n, inertTerm n) := by
    rw [landauK, tsum_inertLog]
    ring_nf
  have h0 : 0 ≤ ∑' n, inertTerm n := tsum_nonneg inertTerm_nonneg
  have h1 : 1 ≤ Real.exp ((1 / 2) * ∑' n, inertTerm n) := Real.one_le_exp (by positivity)
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h3 : 1 / 2 ≤ (Real.sqrt 2)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by positivity) h2
  rw [hK]
  nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg 2)]

end Erdos222Sharp
