/-
Copyright (c) 2026 Adam McKenna. Released under the MIT license; see the file LICENSE.
Authors: Adam McKenna; written by an AI agent (Claude Opus 5.5, Anthropic)
-/
import Erdos222Sharp.Harmonic
import Erdos222
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Lemma A.2: the survivor upper bound

`survivors z d` is the set `S` of `proof.md` §D.1: the `s` with `1 ≤ s < d` such that no inert
prime `p ≤ z` divides `4s - 1` to odd order. Lemma A.2 bounds its size by
`(1 + o(1)) · 2K · d · √(log 4k) / log z` with `k = d/z`. The proof uses the prime number
theorem for primes `≡ 3 (mod 4)` (in mathlib: `Nat.tendsto_card_prime_modEq_mul_log_div_atTop`)
and Lemma A.1 (`harmonic_le`, conditional on `LandauRamanujan`).

`survivors_obstruction` is the Richards step: if `4n ≡ 1` modulo W. Chen's `modulus z`, then
`n - s` is not a sum of two squares for every `s` in `[1, d)` outside `survivors z d`.
-/

namespace Erdos222Sharp

open Real Finset Filter ExactGaps ExactGaps.Fixed
open scoped Classical

/-- The survivors: `1 ≤ s < d` such that every inert prime `p ≤ z` divides `4s - 1` to an even
order. -/
noncomputable def survivors (z d : ℕ) : Finset ℕ :=
  (Ico 1 d).filter fun s => ∀ p : ℕ, Inert p → p ≤ z → Even ((4 * s - 1).factorization p)

/-- The number `π(y; 4, 3)` of primes `q ≤ y` with `q ≡ 3 (mod 4)`. -/
noncomputable def piInert (y : ℝ) : ℕ := #{q ∈ Ioc 0 ⌊y⌋₊ | q.Prime ∧ q ≡ 3 [MOD 4]}

/-- The Richards step: outside the survivors, `n - s` is not a sum of two squares. -/
theorem survivors_obstruction {z d n s : ℕ} (hd : 4 * d ≤ z ^ 2)
    (hm : 4 * n ≡ 1 [MOD modulus z]) (hs : s ∈ Ico 1 d) (hsn : s ≤ n)
    (hleft : s ∉ survivors z d) : ¬ TwoSquares (n - s) := by
  obtain ⟨hs1, hs2⟩ := mem_Ico.mp hs
  simp only [survivors, mem_filter, hs, true_and, not_forall] at hleft
  obtain ⟨p, hp, hpz, hodd⟩ := hleft
  rw [Nat.not_even_iff_odd] at hodd
  have hr : 0 < 4 * s - 1 := by omega
  have ho : ExactOrder p ((4 * s - 1).factorization p) (4 * s - 1) :=
    ⟨Nat.ordProj_dvd _ _, Nat.pow_succ_factorization_not_dvd (by omega) hp.1⟩
  have hf := modulus_lock hp hpz hr (by omega) ho
  have hcong := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 4 * n)).mp hm.symm
  apply obstruction hp hodd
  apply transfer hp ho
  rw [show 4 * (n - s) + (4 * s - 1) = 4 * n - 1 by omega]
  exact hf.trans hcong

/-- The structure of a survivor: `4s - 1 = q v` with `q > z` an inert prime and `v` an odd sum of
two squares with `v z ≤ 4d`. -/
theorem survivor_structure {z d s : ℕ} (hd : 4 * d ≤ z ^ 2) (hs : s ∈ survivors z d) :
    ∃ q v : ℕ, Inert q ∧ z < q ∧ 4 * s - 1 = q * v ∧ v ∈ oddNorms (4 * d / z) := by
  simp only [survivors, mem_filter, mem_Ico] at hs
  obtain ⟨⟨hs1, hs2⟩, hsurv⟩ := hs
  obtain ⟨p, e, hp, he, ho⟩ := odd_inert_divisor (r := 4 * s - 1) (by omega)
  have hpz : z < p := by
    by_contra h
    have he' : (4 * s - 1).factorization p = e := order_eq hp.1 ho
    have := hsurv p hp (by omega)
    rw [he'] at this
    exact Nat.not_even_iff_odd.mpr he this
  obtain ⟨v, hv⟩ := (dvd_pow_self p (by obtain ⟨a, ha⟩ := he; omega : e ≠ 0)).trans ho.1
  have hvp : 0 < v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · rw [h, mul_zero] at hv; omega
    · exact h
  have hzpos : 0 < z := by
    rcases Nat.eq_zero_or_pos z with h | h
    · subst h; simp at hd; omega
    · exact h
  -- v z < v p = 4s - 1 < 4d ≤ z², so v < z.
  have hvz : v * z < 4 * d := by
    have : v * z < v * p := Nat.mul_lt_mul_of_pos_left hpz hvp
    rw [mul_comm v p, ← hv] at this
    omega
  have hvz' : v < z := by
    by_contra h
    have : z * z ≤ v * z := Nat.mul_le_mul_right z (by omega)
    nlinarith
  have hodd : Odd v := by
    by_contra heven
    have hh : Even v := Nat.not_odd_iff_even.mp heven
    have hd2 : 2 ∣ 4 * s - 1 := hv.symm ▸ dvd_mul_of_dvd_right (even_iff_two_dvd.mp hh) p
    omega
  have hts : TwoSquares v := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro q hq hmod
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    have hqz : q ≤ z := ((Nat.le_of_dvd hvp hqd).trans hvz'.le)
    have hqp' : ¬ q ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq hqp hp.1).mp h
      have := Nat.le_of_dvd hvp hqd
      omega
    have hval : (4 * s - 1).factorization q = padicValNat q v := by
      rw [hv, Nat.factorization_mul hp.1.ne_zero hvp.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hqp', zero_add, Nat.factorization_def v hqp, Nat.padicValNat_def]
    rw [← hval]
    exact hsurv q ⟨hqp, hmod⟩ hqz
  refine ⟨p, v, hp, hpz, hv, mem_oddNorms.mpr ⟨⟨hvp, ?_⟩, hodd, hts⟩⟩
  exact (Nat.le_div_iff_mul_le hzpos).mpr hvz.le

/-- The survivors are covered by the pairs `(q, v)`: their number is at most
`∑_{v} π(4d/v; 4, 3)` over the odd sums of two squares `v ≤ 4d/z`. -/
theorem card_survivors_le {z d : ℕ} (hd : 4 * d ≤ z ^ 2) :
    #(survivors z d) ≤ ∑ v ∈ oddNorms (4 * d / z), piInert ((4 * d : ℕ) / (v : ℝ)) := by
  let F := fun v : ℕ => ({q ∈ Ioc 0 ⌊((4 * d : ℕ) : ℝ) / (v : ℝ)⌋₊ | q.Prime ∧ q ≡ 3 [MOD 4]}).image
    (fun q => (q * v + 1) / 4)
  have hsub : survivors z d ⊆ (oddNorms (4 * d / z)).biUnion F := by
    intro s hs
    obtain ⟨q, v, hq, hqz, hqv, hvm⟩ := survivor_structure hd hs
    have hs1 : 1 ≤ s ∧ s < d := by
      simp only [survivors, mem_filter, mem_Ico] at hs; exact hs.1
    have hvp : 0 < v := (mem_oddNorms.mp hvm).1.1
    refine mem_biUnion.mpr ⟨v, hvm, mem_image.mpr ⟨q, ?_, by omega⟩⟩
    simp only [mem_filter, mem_Ioc]
    refine ⟨⟨hq.1.pos, ?_⟩, hq.1, hq.2⟩
    apply Nat.le_floor
    rw [le_div_iff₀ (by exact_mod_cast hvp)]
    have : q * v ≤ 4 * d := by omega
    exact_mod_cast this
  calc #(survivors z d) ≤ #((oddNorms (4 * d / z)).biUnion F) := card_le_card hsub
    _ ≤ ∑ v ∈ oddNorms (4 * d / z), #(F v) := card_biUnion_le
    _ ≤ _ := sum_le_sum fun v _ => card_image_le

/-- **Lemma A.2** (survivor upper bound; conditional on `LandauRamanujan`). For every `η > 0`
there are `z₀` and `k₀` such that for all `z ≥ z₀` and `d = k z` with `k ≥ k₀` and `4d < z²`,
`|S| ≤ (1 + η) · 2K · d · √(log 4k) / log z`, where `k = d/z`. (The hypothesis
`log k = o(log z)` of `proof.md` is not needed for this upper bound and is not assumed.) -/
theorem survivor_upper (hL : LandauRamanujan) {η : ℝ} (hη : 0 < η) :
    ∃ z₀ k₀ : ℝ, ∀ z d : ℕ, z₀ ≤ z → k₀ * z ≤ d → 4 * d < z ^ 2 →
      (#(survivors z d) : ℝ) ≤
        (1 + η) * (2 * landauK) * d * Real.sqrt (Real.log (4 * (d / z : ℝ))) / Real.log z := by
  set η₁ := min (η / 3) 1 with hη₁
  have hη₁p : 0 < η₁ := lt_min (by positivity) one_pos
  have hη₁le : (1 + η₁) ^ 2 ≤ 1 + η := by
    have h1 : η₁ ≤ 1 := min_le_right _ _
    have h2 : η₁ ≤ η / 3 := min_le_left _ _
    nlinarith
  -- Prime number theorem for primes ≡ 3 (mod 4).
  have hpnt := Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := 4) (a := 3) (by norm_num)
  have htot : ((Nat.totient 4 : ℕ) : ℝ)⁻¹ = 1 / 2 := by
    rw [show Nat.totient 4 = 2 by decide]; norm_num
  rw [htot] at hpnt
  have hev : ∀ᶠ y : ℝ in atTop, (piInert y : ℝ) * Real.log y / y ≤ (1 + η₁) / 2 :=
    hpnt.eventually (ge_mem_nhds (by linarith))
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hev
  obtain ⟨V₀, hV₀⟩ := harmonic_le hL hη₁p
  have hK := landauK_pos
  refine ⟨max Y₀ 2, (V₀ : ℝ) + 1, fun z d hz hkd hdz => ?_⟩
  have hz2 : (2 : ℝ) ≤ z := (le_max_right _ _).trans hz
  have hzpos : (0 : ℝ) < z := by linarith
  have hzn : 0 < z := by exact_mod_cast hzpos
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  set V := 4 * d / z with hVdef
  -- V ≥ V₀ and V ≥ 1.
  have hVz : V * z ≤ 4 * d := Nat.div_mul_le_self _ _
  have hdge : ((V₀ : ℝ) + 1) * z ≤ d := hkd
  have hVge : V₀ + 1 ≤ V := by
    rw [hVdef, Nat.le_div_iff_mul_le hzn]
    have : (((V₀ + 1) * z : ℕ) : ℝ) ≤ (4 * d : ℕ) := by push_cast; nlinarith
    exact_mod_cast this
  have hVpos : (0 : ℝ) < V := by exact_mod_cast (show 0 < V by omega)
  have hVr : (V : ℝ) ≤ 4 * (d / z : ℝ) := by
    rw [mul_div_assoc', le_div_iff₀ hzpos]
    exact_mod_cast hVz
  have hharm := hV₀ V (by omega)
  -- Each term: π(4d/v; 4, 3) ≤ (1 + η₁) · 2d / (v log z).
  have hterm : ∀ v ∈ oddNorms V, (piInert ((4 * d : ℕ) / (v : ℝ)) : ℝ) ≤
      (1 + η₁) * (2 * d / Real.log z) * (1 / (v : ℝ)) := by
    intro v hv
    obtain ⟨⟨hv0, hvV⟩, _, _⟩ := mem_oddNorms.mp hv
    have hvpos : (0 : ℝ) < v := by exact_mod_cast hv0
    have hvV' : (v : ℝ) ≤ V := by exact_mod_cast hvV
    set y := ((4 * d : ℕ) : ℝ) / (v : ℝ) with hy
    have hyz : (z : ℝ) ≤ y := by
      rw [hy, le_div_iff₀ hvpos]
      have : ((V * z : ℕ) : ℝ) ≤ ((4 * d : ℕ) : ℝ) := by exact_mod_cast hVz
      push_cast at this ⊢
      nlinarith
    have hyY : Y₀ ≤ y := ((le_max_left _ _).trans hz).trans hyz
    have hypos : 0 < y := by linarith
    have hlogy : Real.log z ≤ Real.log y := Real.log_le_log hzpos hyz
    have h1 := hY₀ y hyY
    rw [div_le_iff₀ hypos] at h1
    have h2 : (piInert y : ℝ) * Real.log z ≤ (1 + η₁) / 2 * y :=
      (mul_le_mul_of_nonneg_left hlogy (Nat.cast_nonneg _)).trans h1
    rw [show (1 + η₁) * (2 * d / Real.log z) * (1 / (v : ℝ)) = (1 + η₁) / 2 * y / Real.log z by
      rw [hy]; push_cast; field_simp; ring]
    rw [le_div_iff₀ hlogz]
    exact h2
  have hcard := card_survivors_le (z := z) (d := d) (by
    have : 4 * d < z ^ 2 := hdz
    omega)
  rw [← hVdef] at hcard
  have hcard' : (#(survivors z d) : ℝ) ≤ ∑ v ∈ oddNorms V, (piInert ((4 * d : ℕ) / (v : ℝ)) : ℝ) := by
    exact_mod_cast hcard
  have hsum : ∑ v ∈ oddNorms V, (piInert ((4 * d : ℕ) / (v : ℝ)) : ℝ) ≤
      (1 + η₁) * (2 * d / Real.log z) * ((1 + η₁) * landauK * Real.sqrt (Real.log V)) := by
    calc _ ≤ ∑ v ∈ oddNorms V, (1 + η₁) * (2 * d / Real.log z) * (1 / (v : ℝ)) := sum_le_sum hterm
      _ = (1 + η₁) * (2 * d / Real.log z) * ∑ v ∈ oddNorms V, 1 / (v : ℝ) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hharm (by positivity)
  have hsq : Real.sqrt (Real.log V) ≤ Real.sqrt (Real.log (4 * (d / z : ℝ))) :=
    Real.sqrt_le_sqrt (Real.log_le_log hVpos hVr)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc (#(survivors z d) : ℝ)
      ≤ (1 + η₁) * (2 * d / Real.log z) * ((1 + η₁) * landauK * Real.sqrt (Real.log V)) :=
        hcard'.trans hsum
    _ = (1 + η₁) ^ 2 * (2 * landauK) * d * Real.sqrt (Real.log V) / Real.log z := by ring
    _ ≤ (1 + η) * (2 * landauK) * d * Real.sqrt (Real.log (4 * (d / z : ℝ))) / Real.log z := by
        apply div_le_div_of_nonneg_right _ hlogz.le
        have hs0 : 0 ≤ Real.sqrt (Real.log V) := Real.sqrt_nonneg _
        have e1 : (1 + η₁) ^ 2 * (2 * landauK) * d * Real.sqrt (Real.log V) ≤
            (1 + η) * (2 * landauK) * d * Real.sqrt (Real.log V) := by
          gcongr
        have e2 : (1 + η) * (2 * landauK) * d * Real.sqrt (Real.log V) ≤
            (1 + η) * (2 * landauK) * d * Real.sqrt (Real.log (4 * (d / z : ℝ))) := by
          gcongr
        exact e1.trans e2

end Erdos222Sharp
