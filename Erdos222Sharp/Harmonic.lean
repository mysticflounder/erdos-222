/-
Copyright (c) 2026 Adam McKenna. Released under the MIT license; see the file LICENSE.
Authors: Adam McKenna; written by an AI agent (Claude Opus 5.5, Anthropic)
-/
import Erdos222Sharp.LandauConstant
import SmallFactors

/-!
# Lemma A.1: the harmonic sum over odd sums of two squares

From Landau's theorem (`LandauRamanujan`) we derive the upper half of Lemma A.1 of `proof.md`:
for every `η > 0` and all large `V`,
`∑_{v ≤ V, v odd, v ∈ B} 1/v ≤ (1 + η) K √(log V)`.
Only this upper bound is used by Theorem B. The odd elements of `B` up to `n` number
`B(n) - B(n/2)`, because the even elements of `B` are exactly the doubles of elements of `B`;
the bound then follows by partial summation.

The finite sets are W. Chen's `ExactGaps.Fixed.oddNorms N`, the odd sums of two squares in
`(0, N]`.
-/

namespace Erdos222Sharp

open Real Finset Filter ExactGaps ExactGaps.Fixed
open scoped Classical

theorem twoSquares_two_mul (m : ℕ) : TwoSquares (2 * m) ↔ TwoSquares m := by
  constructor
  · rintro ⟨a, b, h⟩
    have key : ∀ a b : ℕ, b ≤ a → 2 * m = a ^ 2 + b ^ 2 → TwoSquares m := by
      intro a b hba h
      have hev : Even (a ^ 2 + b ^ 2) := by rw [← h]; exact even_two_mul m
      have hab : Even (a - b) := by
        rw [Nat.even_add, Nat.even_pow' two_ne_zero, Nat.even_pow' two_ne_zero] at hev
        rw [Nat.even_sub hba]
        exact hev
      obtain ⟨t, ht⟩ := hab
      have ha : a = b + 2 * t := by omega
      refine ⟨b + t, t, ?_⟩
      subst ha
      have : 2 * m = 2 * ((b + t) ^ 2 + t ^ 2) := by rw [h]; ring
      omega
    rcases le_total b a with hba | hab
    · exact key a b hba h
    · exact key b a hab (by rw [h]; ring)
  · rintro ⟨x, y, h⟩
    rcases le_total y x with hyx | hxy
    · refine ⟨x + y, x - y, ?_⟩
      subst h
      zify [hyx]
      ring
    · refine ⟨x + y, y - x, ?_⟩
      subst h
      zify [hxy]
      ring

/-- `B(n)` as a natural-number count. -/
theorem countB_natCast (n : ℕ) : countB (n : ℝ) = #{v ∈ Ioc 0 n | TwoSquares v} := by
  simp only [countB, Nat.floor_natCast]
  convert rfl using 3
  exact Iff.rfl

theorem countB_half (n : ℕ) : countB ((n : ℝ) / 2) = #{v ∈ Ioc 0 (n / 2) | TwoSquares v} := by
  have : ⌊(n : ℝ) / 2⌋₊ = n / 2 := by
    have h := Nat.floor_div_eq_div (K := ℝ) n 2
    simpa using h
  simp only [countB, this]
  convert rfl using 3
  exact Iff.rfl

/-- The odd elements of `B` in `(0, n]` number `B(n) - B(n/2)`. -/
theorem card_oddNorms (n : ℕ) :
    (#(oddNorms n) : ℝ) = #{v ∈ Ioc 0 n | TwoSquares v} - #{v ∈ Ioc 0 (n / 2) | TwoSquares v} := by
  classical
  have hsplit := card_filter_add_card_filter_not (s := {v ∈ Ioc 0 n | TwoSquares v})
    (p := fun v => Odd v)
  have hodd : {v ∈ {v ∈ Ioc 0 n | TwoSquares v} | Odd v} = oddNorms n := by
    ext v
    simp only [mem_filter, mem_oddNorms, mem_Ioc]
    tauto
  have heven : #{v ∈ {v ∈ Ioc 0 n | TwoSquares v} | ¬ Odd v} =
      #{v ∈ Ioc 0 (n / 2) | TwoSquares v} := by
    symm
    apply card_bij (fun m _ => 2 * m)
    · intro m hm
      simp only [mem_filter, mem_Ioc] at hm ⊢
      refine ⟨⟨⟨by omega, by omega⟩, (twoSquares_two_mul m).mpr hm.2⟩, ?_⟩
      rw [Nat.not_odd_iff_even]
      exact even_two_mul m
    · intro a _ b _ h
      omega
    · intro v hv
      simp only [mem_filter, mem_Ioc, Nat.not_odd_iff_even] at hv
      obtain ⟨⟨⟨h0, hn⟩, hts⟩, ⟨m, hm⟩⟩ := hv
      refine ⟨m, ?_, by omega⟩
      simp only [mem_filter, mem_Ioc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [← twoSquares_two_mul, show 2 * m = v by omega]
      exact hts
  rw [hodd, heven] at hsplit
  rw [← hsplit]
  push_cast
  ring

/-- From Landau's theorem: for every `δ` with `0 < δ < K`, eventually the number of odd elements
of `B` up to `n` is at most `(K/2 + 3δ/2) n / √(log n)`. -/
theorem odd_count_le (hL : LandauRamanujan) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₁ : ℕ, 3 ≤ n₁ ∧ ∀ n : ℕ, n₁ ≤ n →
      (#(oddNorms n) : ℝ) ≤ (landauK / 2 + 3 * δ / 2) * n / Real.sqrt (Real.log n) := by
  have hev : ∀ᶠ x : ℝ in atTop, |(countB x : ℝ) * Real.sqrt (Real.log x) / x - landauK| < δ :=
    (Metric.tendsto_nhds.mp hL) δ hδ
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (max (2 * X₀) 3)
  have hn₁3 : (3 : ℝ) ≤ n₁ := (le_max_right _ _).trans hn₁
  refine ⟨n₁, by exact_mod_cast hn₁3, fun n hn => ?_⟩
  have hn' : (n₁ : ℝ) ≤ n := by exact_mod_cast hn
  have hn3 : (3 : ℝ) ≤ n := hn₁3.trans hn'
  have hnX : X₀ ≤ (n : ℝ) / 2 := by
    have := (le_max_left _ _).trans (hn₁.trans hn'); linarith
  have hnX' : X₀ ≤ (n : ℝ) := by linarith
  have h1 := hX₀ n hnX'
  have h2 := hX₀ ((n : ℝ) / 2) hnX
  rw [countB_natCast] at h1
  rw [countB_half] at h2
  set A := (#{v ∈ Ioc 0 n | TwoSquares v} : ℝ)
  set A2 := (#{v ∈ Ioc 0 (n / 2) | TwoSquares v} : ℝ)
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log ((n : ℝ) / 2) := Real.log_pos (by linarith)
  have hs : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr hlog
  have hs2 : 0 < Real.sqrt (Real.log ((n : ℝ) / 2)) := Real.sqrt_pos.mpr hlog2
  have hss : Real.sqrt (Real.log ((n : ℝ) / 2)) ≤ Real.sqrt (Real.log n) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by linarith) (by linarith))
  have hnpos : (0 : ℝ) < n := by linarith
  have hA : A * Real.sqrt (Real.log n) ≤ (landauK + δ) * n := by
    have := (abs_lt.mp h1).2
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hnpos] at this
    linarith
  have hA2 : (landauK - δ) * ((n : ℝ) / 2) ≤ A2 * Real.sqrt (Real.log ((n : ℝ) / 2)) := by
    have := (abs_lt.mp h2).1
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (by linarith)] at this
    linarith
  have hA2' : (landauK - δ) * ((n : ℝ) / 2) ≤ A2 * Real.sqrt (Real.log n) := by
    refine hA2.trans (mul_le_mul_of_nonneg_left hss (by positivity))
  rw [card_oddNorms, le_div_iff₀ hs]
  nlinarith

/-- `1/(n √(log n)) ≤ 2 (√(log n) - √(log (n-1)))` for `n ≥ 3`. -/
theorem inv_mul_sqrt_log_le {x : ℝ} (hx : 3 ≤ x) :
    1 / (x * Real.sqrt (Real.log x)) ≤
      2 * (Real.sqrt (Real.log x) - Real.sqrt (Real.log (x - 1))) := by
  have hl1 : 0 < Real.log (x - 1) := Real.log_pos (by linarith)
  have hl : Real.log (x - 1) < Real.log x := Real.log_lt_log (by linarith) (by linarith)
  set a := Real.sqrt (Real.log x)
  set b := Real.sqrt (Real.log (x - 1))
  have ha2 : a ^ 2 = Real.log x := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = Real.log (x - 1) := Real.sq_sqrt hl1.le
  have hb : 0 < b := Real.sqrt_pos.mpr hl1
  have hba : b ≤ a := Real.sqrt_le_sqrt hl.le
  have hdiff : 1 / x ≤ Real.log x - Real.log (x - 1) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have h := Real.one_sub_inv_le_log_of_pos (x := x / (x - 1)) (by apply div_pos <;> linarith)
    have : 1 - (x / (x - 1))⁻¹ = 1 / x := by
      field_simp
      ring
    linarith
  have hxpos : 0 < x := by linarith
  have hapos : 0 < a := lt_of_lt_of_le hb hba
  rw [div_le_iff₀ (by positivity)]
  have key : 1 ≤ x * ((a - b) * (a + b)) := by
    have : (a - b) * (a + b) = Real.log x - Real.log (x - 1) := by nlinarith
    rw [this]
    have := mul_le_mul_of_nonneg_left hdiff hxpos.le
    rwa [mul_one_div_cancel hxpos.ne'] at this
  nlinarith [mul_nonneg hxpos.le (sub_nonneg.mpr hba)]

/-- Partial summation for the harmonic sum over `oddNorms`. -/
theorem harmonic_eq (V : ℕ) :
    ∑ v ∈ oddNorms V, 1 / (v : ℝ) =
      (#(oddNorms V) : ℝ) / (V + 1) +
        ∑ i ∈ range V, (#(oddNorms (i + 1)) : ℝ) / ((i + 1) * (i + 2)) := by
  induction V with
  | zero => simp [oddNorms]
  | succ V ih =>
    classical
    have hins : oddNorms (V + 1) =
        if Odd (V + 1) ∧ TwoSquares (V + 1) then insert (V + 1) (oddNorms V) else oddNorms V := by
      ext v
      split_ifs with h
      · simp only [mem_insert, mem_oddNorms]
        constructor
        · rintro ⟨⟨h0, hv⟩, ho, ht⟩
          rcases Nat.lt_or_ge v (V + 1) with hlt | hge
          · exact Or.inr ⟨⟨h0, by omega⟩, ho, ht⟩
          · exact Or.inl (by omega)
        · rintro (rfl | ⟨⟨h0, hv⟩, ho, ht⟩)
          · exact ⟨⟨by omega, le_rfl⟩, h⟩
          · exact ⟨⟨h0, by omega⟩, ho, ht⟩
      · simp only [mem_oddNorms]
        constructor
        · rintro ⟨⟨h0, hv⟩, ho, ht⟩
          rcases Nat.lt_or_ge v (V + 1) with hlt | hge
          · exact ⟨⟨h0, by omega⟩, ho, ht⟩
          · exact (h (by rw [show V + 1 = v by omega]; exact ⟨ho, ht⟩)).elim
        · rintro ⟨⟨h0, hv⟩, ho, ht⟩
          exact ⟨⟨h0, by omega⟩, ho, ht⟩
    have hnot : V + 1 ∉ oddNorms V := by
      rw [mem_oddNorms]; omega
    rw [sum_range_succ, hins]
    split_ifs with h
    · rw [sum_insert hnot, card_insert_of_notMem hnot, ih]
      push_cast
      field_simp
      ring
    · rw [ih]
      push_cast
      field_simp
      ring

/-- **Lemma A.1, upper half** (conditional on `LandauRamanujan`): for every `η > 0` there is
`V₀` such that `∑_{v ≤ V, v odd, v ∈ B} 1/v ≤ (1 + η) K √(log V)` for all `V ≥ V₀`. -/
theorem harmonic_le (hL : LandauRamanujan) {η : ℝ} (hη : 0 < η) :
    ∃ V₀ : ℕ, ∀ V : ℕ, V₀ ≤ V →
      ∑ v ∈ oddNorms V, 1 / (v : ℝ) ≤ (1 + η) * landauK * Real.sqrt (Real.log V) := by
  have hK := landauK_pos
  set δ := min (η * landauK / 4) (landauK / 2) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδK : δ < landauK := (min_le_right _ _).trans_lt (by linarith)
  have hδη : 4 * δ ≤ η * landauK := by
    have := min_le_left (η * landauK / 4) (landauK / 2); linarith
  obtain ⟨n₁, hn₁3, hn₁⟩ := odd_count_le hL hδ
  set C := landauK / 2 + 3 * δ / 2
  -- The constant part of the bound.
  set E : ℝ := 1 + n₁
  -- Choose V₀ with E ≤ δ √(log V₀).
  have hev : ∀ᶠ V : ℕ in atTop, E ≤ δ * Real.sqrt (Real.log V) := by
    have t : Tendsto (fun V : ℕ => δ * Real.sqrt (Real.log V)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
        tendsto_natCast_atTop_atTop)).const_mul_atTop hδ
    exact t.eventually (eventually_ge_atTop E)
  obtain ⟨V₁, hV₁⟩ := eventually_atTop.mp hev
  refine ⟨max V₁ n₁, fun V hV => ?_⟩
  have hVn : n₁ ≤ V := (le_max_right _ _).trans hV
  have hV3 : (3 : ℝ) ≤ V := by exact_mod_cast (hn₁3.trans hVn)
  have hE := hV₁ V ((le_max_left _ _).trans hV)
  rw [harmonic_eq]
  -- The first term is at most 1.
  have hfirst : (#(oddNorms V) : ℝ) / (V + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : #(oddNorms V) ≤ V := by
      calc #(oddNorms V) ≤ #(Ioc 0 V) := card_le_card (filter_subset _ _)
        _ = V := by simp
    have : (#(oddNorms V) : ℝ) ≤ V := by exact_mod_cast this
    linarith
  -- Split the sum at n₁.
  have hsum : ∑ i ∈ range V, (#(oddNorms (i + 1)) : ℝ) / ((i + 1) * (i + 2)) ≤
      n₁ + 2 * C * Real.sqrt (Real.log V) := by
    rw [← sum_range_add_sum_Ico _ (show n₁ ≤ V from hVn)]
    have hlow : ∑ i ∈ range n₁, (#(oddNorms (i + 1)) : ℝ) / ((i + 1) * (i + 2)) ≤ n₁ := by
      have : ∀ i ∈ range n₁, (#(oddNorms (i + 1)) : ℝ) / ((i + 1) * (i + 2)) ≤ 1 := by
        intro i _
        rw [div_le_one (by positivity)]
        have : #(oddNorms (i + 1)) ≤ i + 1 := by
          calc #(oddNorms (i + 1)) ≤ #(Ioc 0 (i + 1)) := card_le_card (filter_subset _ _)
            _ = i + 1 := by simp
        have : (#(oddNorms (i + 1)) : ℝ) ≤ i + 1 := by exact_mod_cast this
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        nlinarith
      calc _ ≤ ∑ i ∈ range n₁, (1 : ℝ) := sum_le_sum this
        _ = n₁ := by simp
    have hhigh : ∑ i ∈ Ico n₁ V, (#(oddNorms (i + 1)) : ℝ) / ((i + 1) * (i + 2)) ≤
        2 * C * Real.sqrt (Real.log V) := by
      let φ : ℕ → ℝ := fun j => Real.sqrt (Real.log j)
      have hterm : ∀ i ∈ Ico n₁ V, (#(oddNorms (i + 1)) : ℝ) / ((i + 1) * (i + 2)) ≤
          2 * C * (φ (i + 1) - φ i) := by
        intro i hi
        have hi1 : n₁ ≤ i + 1 := by have := (mem_Ico.mp hi).1; omega
        have hi3 : (3 : ℝ) ≤ (i : ℝ) + 1 := by
          have : (3 : ℝ) ≤ n₁ := by exact_mod_cast hn₁3
          have : (n₁ : ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
          linarith
        have hc := hn₁ (i + 1) hi1
        push_cast at hc
        have hlog : 0 < Real.log ((i : ℝ) + 1) := Real.log_pos (by linarith)
        have hs : 0 < Real.sqrt (Real.log ((i : ℝ) + 1)) := Real.sqrt_pos.mpr hlog
        have htel := inv_mul_sqrt_log_le hi3
        rw [show (i : ℝ) + 1 - 1 = i by ring] at htel
        have hC : 0 < C := by positivity
        simp only [φ]
        push_cast
        calc (#(oddNorms (i + 1)) : ℝ) / ((i + 1) * (i + 2))
            ≤ C * ((i : ℝ) + 1) / Real.sqrt (Real.log ((i : ℝ) + 1)) / ((i + 1) * (i + 2)) :=
              div_le_div_of_nonneg_right hc (by positivity)
          _ ≤ C * (1 / (((i : ℝ) + 1) * Real.sqrt (Real.log ((i : ℝ) + 1)))) := by
              rw [div_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
              have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
              have h1 : 0 < C * ((i : ℝ) + 1) := by positivity
              nlinarith [mul_pos h1 hs, mul_pos (mul_pos h1 hs) (show (0:ℝ) < (i:ℝ) + 1 by linarith)]
          _ ≤ C * (2 * (Real.sqrt (Real.log ((i : ℝ) + 1)) - Real.sqrt (Real.log (i : ℝ)))) :=
              mul_le_mul_of_nonneg_left htel hC.le
          _ = _ := by ring
      calc _ ≤ ∑ i ∈ Ico n₁ V, 2 * C * (φ (i + 1) - φ i) := sum_le_sum hterm
        _ = 2 * C * (φ V - φ n₁) := by
            rw [← mul_sum]
            congr 1
            rw [sum_Ico_eq_sum_range]
            have h := sum_range_sub (fun j => φ (n₁ + j)) (V - n₁)
            simp only [← add_assoc, add_zero, Nat.add_sub_cancel' hVn] at h
            exact h
        _ ≤ 2 * C * φ V := by
            have : 0 ≤ φ n₁ := Real.sqrt_nonneg _
            have : 0 < C := by positivity
            nlinarith
    linarith
  have hfin : 1 + (n₁ + 2 * C * Real.sqrt (Real.log V)) ≤
      (1 + η) * landauK * Real.sqrt (Real.log V) := by
    have hs : 0 ≤ Real.sqrt (Real.log V) := Real.sqrt_nonneg _
    have : 2 * C = landauK + 3 * δ := by simp only [C]; ring
    rw [this]
    have h4 : (landauK + 4 * δ) * Real.sqrt (Real.log V) ≤
        (1 + η) * landauK * Real.sqrt (Real.log V) := by
      apply mul_le_mul_of_nonneg_right _ hs; linarith
    simp only [E] at hE
    nlinarith
  linarith

end Erdos222Sharp
