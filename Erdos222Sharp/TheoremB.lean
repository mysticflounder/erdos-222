/-
Copyright (c) 2026 Adam McKenna. Released under the MIT license; see the file LICENSE.
Authors: Adam McKenna; written by an AI agent (Claude Opus 5.5, Anthropic)
-/
import Erdos222Sharp.Reduction

/-!
# Theorem B: `G(X) > F(X) / 25427` for all large `X`

Conditional on `LandauRamanujan` (Landau's theorem). W. Chen's theorems
`ExactGaps.Fast.sharp_linear`, `ExactGaps.Fast.distribution` and
`ExactGaps.Fast.count_from_windows` (github.com/mengxing2514/exact-gaps-lean, commit
`29110cb4838488837d1bdaa09e5d530bfe597ab5`) are used as proved theorems.

`sharp_linear distribution` gives `LinearCover c` for `c = 1/16635.55`, since
`24000 · log 2 < 16635.55`. Theorem A then gives empty intervals of length at least
`(1 - 10⁻⁶) · c/(2K) · F(X) > F(X)/25426.9` in every window, using `K < 0.76423`
(`landauK_lt`). `count_from_windows` with `β = 1/25427` turns this into the count of long pairs.
-/

namespace Erdos222Sharp

open Real Finset Filter ExactGaps ExactGaps.Fixed ExactGaps.Fast

/-- The covering constant used for Theorem B. -/
theorem linearCover_sharp : LinearCover (100 / 1663555) :=
  sharp_linear distribution (by norm_num) (by
    have := Real.log_two_lt_d9
    nlinarith)

theorem const_lt : (1 / 254269 * 10 : ℝ) < (1 - 1 / 10 ^ 6) * ((100 / 1663555) / (2 * landauK)) := by
  have hK := landauK_pos
  have hK' := landauK_lt
  rw [mul_div_assoc', lt_div_iff₀ (by positivity)]
  nlinarith

theorem eventually_fullScale_pos : ∀ᶠ X : ℕ in atTop, 0 < fullScale X := by
  have tL : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have tA : Tendsto (fun X : ℕ => logThree X) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tL)
  have tB : Tendsto (fun X : ℕ => Real.log (logThree X)) atTop atTop :=
    Real.tendsto_log_atTop.comp tA
  filter_upwards [tL.eventually (eventually_gt_atTop 0), tA.eventually (eventually_gt_atTop 0),
    tB.eventually (eventually_gt_atTop 0)] with X h1 h2 h3
  unfold fullScale
  have : 0 < Real.sqrt (Real.log (logThree X)) := Real.sqrt_pos.mpr h3
  positivity

/-- Uniform windows (conditional on `LandauRamanujan`): for all large `Y` and every `y`, the
interval `[y, y + Y)` contains `n, d` with `y + d ≤ n`, `d > F(Y)/25426.9` and
`(n - d, n) ∩ B = ∅`. -/
theorem windows_sharp (hL : LandauRamanujan) :
    ∀ᶠ Y : ℕ in atTop, ∀ y : ℕ, ∃ n d : ℕ, y + d ≤ n ∧ n < y + Y ∧ 0 < d ∧
      (1 / 254269 * 10 : ℝ) * fullScale Y < d ∧ EmptyInterior n d := by
  have hred := reduction hL (by norm_num) linearCover_sharp (η := 1 / 10 ^ 6) (by norm_num)
  filter_upwards [hred, eventually_fullScale_pos] with Y hY hF y
  obtain ⟨n, d, h1, h2, h3, h4⟩ := hY y
  have hlt : (1 / 254269 * 10 : ℝ) * fullScale Y <
      (1 - 1 / 10 ^ 6) * ((100 / 1663555) / (2 * landauK)) * fullScale Y :=
    mul_lt_mul_of_pos_right const_lt hF
  have hd : (1 / 254269 * 10 : ℝ) * fullScale Y < d := hlt.trans_le h3
  refine ⟨n, d, h1, h2, ?_, hd, h4⟩
  have : (0 : ℝ) < d := lt_trans (by positivity) hd
  exact_mod_cast this

/-- **Theorem B**, count of long pairs (conditional on `LandauRamanujan`): for each
`0 < ε ≤ 1` and all large `X`, at least `X^{1-ε}` distinct consecutive pairs of sums of two
squares in `(X/2, X)` differ by more than `ε · F(X) / 25427`. -/
theorem many_pairs (hL : LandauRamanujan) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ X : ℝ in atTop, X ^ (1 - ε) ≤ (#(longPairs X (ε * fullScale X / 25427)) : ℝ) := by
  have h := count_from_windows (β := 1 / 25427) (c := 1 / 254269 * 10)
    (by norm_num) (by norm_num) (windows_sharp hL) ε hε hε1
  filter_upwards [h] with X hX
  rwa [show ε * fullScale X / 25427 = 1 / 25427 * ε * fullScale X by ring]

/-- **Theorem B** (conditional on `LandauRamanujan`): for all large `X`, the largest gap
`G(X)` between consecutive sums of two squares in `(X/2, X)` exceeds `F(X) / 25427`. -/
theorem max_gap (hL : LandauRamanujan) :
    ∀ᶠ X : ℝ in atTop, fullScale X / 25427 < (maxGapReal X : ℝ) := by
  filter_upwards [many_pairs hL 1 one_pos le_rfl] with X h
  rw [sub_self, Real.rpow_zero, one_mul] at h
  have hp : 1 ≤ #(longPairs X (fullScale X / 25427)) := by exact_mod_cast h
  obtain ⟨⟨a, b⟩, hm⟩ := Finset.card_pos.mp hp
  obtain ⟨ha, hb, hg, hd⟩ := mem_longPairs.mp hm
  have hle : b - a ≤ maxGapReal X :=
    Finset.le_sup (f := fun p : ℕ × ℕ => p.2 - p.1) (b := (a, b))
      (mem_realPairs.mpr ⟨ha, hb, hg⟩)
  have hbc : (b : ℝ) - a ≤ maxGapReal X := by
    rw [← Nat.cast_sub hg.1.le]
    exact_mod_cast hle
  exact hd.trans_le hbc

end Erdos222Sharp
