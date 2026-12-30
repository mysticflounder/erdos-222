/-
Copyright (c) 2026 Adam McKenna. Released under the MIT license; see the file LICENSE.
Authors: Adam McKenna; written by an AI agent (Claude Opus 5.5, Anthropic)
-/
import Erdos222Sharp.Survivors

/-!
# Theorem A (§A.4 of `proof.md`): the reduction

If W. Chen's covering statement `ExactGaps.Fast.LinearCover c` holds, then for every `η > 0`
and all large `X`, every interval `[y, y + X)` contains `n, d` with `y + d ≤ n`,
`(n - d, n) ∩ B = ∅` and `d ≥ (1 - η) · (c / (2K)) · F(X)`, where
`F(X) = log X · log₃X / √(log₄X)` is Chen's `ExactGaps.Fast.fullScale`.

The proof is §A.4 with W. Chen's Richards modulus `ExactGaps.modulus z`, `z = ⌊log X / 512⌋`
(the cutoff `z` does not enter the leading constant), and the sharp survivor bound
`survivor_upper` (Lemma A.2). It is conditional on `LandauRamanujan` through Lemma A.1.
-/

namespace Erdos222Sharp

open Real Finset Filter ExactGaps ExactGaps.Fixed ExactGaps.Fast
open scoped Classical

/-- Elementary inequalities between the scales used in `reduction_core`. -/
theorem scale_algebra {L J A B z d lam k₁ C₁ F : ℝ} (hL : 1024 ≤ L) (hAJ : A < J) (hBA : B ≤ A)
    (hA1 : 1 ≤ A) (hsB : 4096 * lam + 1 ≤ Real.sqrt B) (hsA : k₁ / 512 + 1 ≤ lam * Real.sqrt A)
    (hJL : C₁ * J ≤ L) (hC₁ : C₁ = 2 ^ 22 * lam + 1) (hlam : 0 < lam) (hk₁ : 1 ≤ k₁)
    (hF : F = L * A / Real.sqrt B) (hzle : z ≤ L / 512) (hzge : L / 1024 ≤ z)
    (hdle : d ≤ lam * F) (hdgt : lam * F - 1 < d) :
    F ≤ L * A ∧ L ≤ F ∧ k₁ * z ≤ d ∧ 4 * (d / z) ≤ A ∧ 4 * d < z ^ 2 ∧
      d * Real.sqrt B ≤ lam * (L * A) := by
  have hLpos : 0 < L := by linarith
  have hApos : 0 < A := by linarith
  have hsB1 : 1 ≤ Real.sqrt B := by linarith
  have hsBpos : 0 < Real.sqrt B := by linarith
  have hsBA : Real.sqrt B ≤ Real.sqrt A := Real.sqrt_le_sqrt hBA
  have hsA1 : 1 ≤ Real.sqrt A := by rw [Real.one_le_sqrt]; exact hA1
  have hsAA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hApos.le
  have hLA : 0 < L * A := mul_pos hLpos hApos
  have hFB : F * Real.sqrt B = L * A := by rw [hF]; field_simp
  have hFle : F ≤ L * A := by
    have := mul_le_mul_of_nonneg_left hsB1 hLA.le
    nlinarith
  have hFpos : 0 < F := by rw [hF]; positivity
  have hFge : L * Real.sqrt A ≤ F := by
    have h1 : Real.sqrt A * Real.sqrt B ≤ A := by
      have := mul_le_mul_of_nonneg_left hsBA (Real.sqrt_nonneg A); linarith
    have h2 : L * Real.sqrt A * Real.sqrt B ≤ F * Real.sqrt B := by
      rw [hFB]; have := mul_le_mul_of_nonneg_left h1 hLpos.le; linarith
    exact le_of_mul_le_mul_right h2 hsBpos
  have hFL : L ≤ F := by
    have := mul_le_mul_of_nonneg_left hsA1 hLpos.le; linarith
  have hzpos : 0 < z := by linarith
  have hkz : k₁ * z ≤ d := by
    have h2 : k₁ * z ≤ k₁ * (L / 512) := mul_le_mul_of_nonneg_left hzle (by linarith)
    have h3 : (k₁ / 512 + 1) * L ≤ lam * Real.sqrt A * L := mul_le_mul_of_nonneg_right hsA hLpos.le
    have h4 : lam * (L * Real.sqrt A) ≤ lam * F := mul_le_mul_of_nonneg_left hFge hlam.le
    linarith only [h2, h3, h4, hdgt, hL]
  have hdB : d * Real.sqrt B ≤ lam * (L * A) := by
    have := mul_le_mul_of_nonneg_right hdle hsBpos.le
    rw [mul_assoc, hFB] at this; exact this
  have h4dz : 4 * (d / z) ≤ A := by
    rw [mul_div_assoc', div_le_iff₀ hzpos]
    have h3 : 4 * lam * (L * A) ≤ A * (L / 1024) * Real.sqrt B := by
      have : 4 * lam * (L * A) * 1024 ≤ (4096 * lam) * (L * A) := by linarith
      have h' := mul_le_mul_of_nonneg_left (show 4096 * lam ≤ Real.sqrt B by linarith) hLA.le
      nlinarith
    have h4 : 4 * d * Real.sqrt B ≤ A * (L / 1024) * Real.sqrt B := by linarith
    have h5 : 4 * d ≤ A * (L / 1024) := le_of_mul_le_mul_right h4 hsBpos
    have h6 : A * (L / 1024) ≤ A * z := mul_le_mul_of_nonneg_left hzge hApos.le
    linarith
  have hdz2 : 4 * d < z ^ 2 := by
    have h1 : d ≤ lam * (L * A) := hdle.trans (mul_le_mul_of_nonneg_left hFle hlam.le)
    have h2 : lam * (L * A) < lam * (L * J) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hAJ hLpos) hlam
    have hC₁p : 0 < C₁ := by rw [hC₁]; positivity
    have h3 : lam * (L * J) * C₁ ≤ lam * L * L := by
      have := mul_le_mul_of_nonneg_left hJL (mul_pos hlam hLpos).le; linarith
    have h4 : 4 * (lam * L * L) ≤ (L / 1024) ^ 2 * C₁ := by
      rw [hC₁]
      have : 0 ≤ L * L := by positivity
      nlinarith
    have h5 : (L / 1024) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by positivity) hzge 2
    have h6 : 4 * d * C₁ < z ^ 2 * C₁ := by
      have := mul_lt_mul_of_pos_right (show 4 * d < 4 * (lam * (L * J)) by linarith) hC₁p
      have := mul_le_mul_of_nonneg_right h5 hC₁p.le
      linarith
    exact lt_of_mul_lt_mul_right h6 hC₁p.le
  exact ⟨hFle, hFL, hkz, h4dz, hdz2, hdB⟩

set_option maxHeartbeats 4000000 in
theorem reduction_core (hL : LandauRamanujan) {c : ℝ} (hc : 0 < c) (hcov : LinearCover c)
    {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2) :
    ∀ᶠ X : ℕ in atTop, ∀ y : ℕ, ∃ n d : ℕ, y + d ≤ n ∧ n < y + X ∧
      (1 - η) * (c / (2 * landauK)) * fullScale X ≤ d ∧ EmptyInterior n d := by
  have hK := landauK_pos
  have hK2 := landauK_ge_half
  set μ := c / (2 * landauK) with hμ
  have hμp : 0 < μ := by positivity
  have hμc : μ ≤ c := by
    rw [hμ, div_le_iff₀ (by positivity)]; nlinarith
  set lam := (1 - η / 2) * μ with hlam
  have hlamp : 0 < lam := by
    have : 0 < 1 - η / 2 := by linarith
    positivity
  have hlamc : lam ≤ c := by
    have : lam ≤ μ := by rw [hlam]; nlinarith
    linarith
  set η₁ := η / 8 with hη₁
  have hη₁p : 0 < η₁ := by positivity
  have hcomb : (1 + η₁) ^ 2 * (1 - η / 2) ≤ 1 := by
    rw [hη₁, show (1 + η / 8) ^ 2 * (1 - η / 2) = 1 - (η / 4 + 7 * η ^ 2 / 64 + η ^ 3 / 128) by
      ring]
    have : 0 ≤ η / 4 + 7 * η ^ 2 / 64 + η ^ 3 / 128 := by positivity
    linarith
  obtain ⟨z₀, k₀, hsurv⟩ := survivor_upper hL hη₁p
  set k₁ := max k₀ 1 with hk₁
  have hk₁1 : 1 ≤ k₁ := le_max_right _ _
  -- Scales.
  let Lf : ℕ → ℝ := fun X => Real.log X
  have tL : Tendsto Lf atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have tJ : Tendsto (fun X => Real.log (Lf X)) atTop atTop := Real.tendsto_log_atTop.comp tL
  have tA : Tendsto (fun X => Real.log (Real.log (Lf X))) atTop atTop :=
    Real.tendsto_log_atTop.comp tJ
  have tB : Tendsto (fun X => Real.log (Real.log (Real.log (Lf X)))) atTop atTop :=
    Real.tendsto_log_atTop.comp tA
  have tsA : Tendsto (fun X => lam * Real.sqrt (Real.log (Real.log (Lf X)))) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tA).const_mul_atTop hlamp
  let Z : ℕ → ℕ := fun X => ⌊Lf X / 512⌋₊
  have tZ : Tendsto Z atTop atTop :=
    tendsto_nat_floor_atTop.comp (tL.atTop_div_const (by norm_num : (0 : ℝ) < 512))
  have tZr : Tendsto (fun X => (Z X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tZ
  set C₁ := 2 ^ 22 * lam + 1 with hC₁
  have hC₁p : 0 < C₁ := by positivity
  filter_upwards [hcov, tZ.eventually chebyshev_bound, tL.eventually (eventually_ge_atTop 1024),
    tL.eventually (eventually_ge_atTop (4 / (η * μ))),
    tZr.eventually (eventually_ge_atTop z₀),
    tJ.eventually (eventually_ge_atTop ((1 + η₁) * Real.log 1024 / η₁)),
    tA.eventually (eventually_ge_atTop 1),
    tB.eventually (eventually_ge_atTop ((4096 * lam + 1) ^ 2)),
    tsA.eventually (eventually_ge_atTop (k₁ / 512 + 1)),
    tL.eventually (log_vanish C₁ hC₁p)]
    with X hav hcheb hL1024 hLeta hz0 hJ hA1 hB hsA hJL
  -- Name the scales.
  set L := Real.log (X : ℝ) with hLdef
  set J := Real.log L with hJdef
  set A := Real.log J with hAdef
  set B := Real.log A with hBdef
  change 1024 ≤ L at hL1024
  change 4 / (η * μ) ≤ L at hLeta
  change (1 + η₁) * Real.log 1024 / η₁ ≤ J at hJ
  change 1 ≤ A at hA1
  change (4096 * lam + 1) ^ 2 ≤ B at hB
  change k₁ / 512 + 1 ≤ lam * Real.sqrt A at hsA
  change C₁ * J ≤ L at hJL
  have hLpos : 0 < L := by linarith
  have hJpos : 0 < J := by
    have : 0 < (1 + η₁) * Real.log 1024 / η₁ := by
      have : 0 < Real.log 1024 := Real.log_pos (by norm_num)
      positivity
    linarith
  have hAJ : A < J := by
    have := Real.log_le_sub_one_of_pos hJpos; rw [← hAdef] at this; linarith
  have hBA : B ≤ A := by
    have := Real.log_le_sub_one_of_pos (show 0 < A by linarith); rw [← hBdef] at this; linarith
  have hsB : 4096 * lam + 1 ≤ Real.sqrt B := Real.le_sqrt_of_sq_le hB
  set F := fullScale (X : ℝ) with hFdef
  have hF : F = L * A / Real.sqrt B := rfl
  set z := Z X with hzdef
  have hzle : (z : ℝ) ≤ L / 512 := Nat.floor_le (by positivity)
  have hzgt : L / 512 - 1 < (z : ℝ) := by
    have := Nat.lt_floor_add_one (L / 512); simp only [hzdef, Z]; linarith
  have hzge : L / 1024 ≤ (z : ℝ) := by linarith
  have hzpos : (0 : ℝ) < z := by linarith
  have hFpos : 0 < F := by
    rw [hF]; have : 0 < Real.sqrt B := by linarith
    have : 0 < A := by linarith
    positivity
  set d := ⌊lam * F⌋₊ with hddef
  have hdle : (d : ℝ) ≤ lam * F := Nat.floor_le (mul_nonneg hlamp.le hFpos.le)
  have hdgt : lam * F - 1 < (d : ℝ) := by have := Nat.lt_floor_add_one (lam * F); linarith
  obtain ⟨hFle, hFL, hkz, h4dz, hdz2r, hdB⟩ := scale_algebra hL1024 hAJ hBA hA1 hsB hsA hJL hC₁
    hlamp hk₁1 hF hzle hzge hdle hdgt
  have hkd : k₀ * z ≤ d :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hzpos.le).trans hkz
  have hdpos : (0 : ℝ) < d := lt_of_lt_of_le (by nlinarith) hkz
  have hdz2 : 4 * d < z ^ 2 := by exact_mod_cast hdz2r
  have hz1 : (1 : ℝ) ≤ z := by linarith
  -- The survivor bound.
  have hS := hsurv z d hz0 hkd hdz2
  set S := survivors z d with hSdef
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hlog4 : Real.log (4 * ((d : ℝ) / z)) ≤ B := Real.log_le_log (by positivity) h4dz
  have hsq : Real.sqrt (Real.log (4 * ((d : ℝ) / z))) ≤ Real.sqrt B := Real.sqrt_le_sqrt hlog4
  have hSz : (S.card : ℝ) * Real.log z ≤ (1 + η₁) * (2 * landauK) * (lam * (L * A)) := by
    rw [le_div_iff₀ hlogz] at hS
    refine hS.trans ?_
    have : (1 + η₁) * (2 * landauK) * d * Real.sqrt (Real.log (4 * ((d : ℝ) / z))) ≤
        (1 + η₁) * (2 * landauK) * (d * Real.sqrt B) := by
      rw [mul_assoc ((1 + η₁) * (2 * landauK))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity))
        (by positivity)
    exact this.trans (mul_le_mul_of_nonneg_left hdB (by positivity))
  have hlogL : J ≤ (1 + η₁) * Real.log z := by
    have h1 : Real.log (L / 1024) ≤ Real.log z := Real.log_le_log (by positivity) hzge
    rw [Real.log_div hLpos.ne' (by norm_num)] at h1
    rw [div_le_iff₀ hη₁p] at hJ
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + η₁ by linarith)
    linarith
  have hcard : (S.card : ℝ) * Real.log (Real.log X) ≤ c * logThree X * Real.log X := by
    change (S.card : ℝ) * J ≤ c * A * L
    have h1 : (S.card : ℝ) * J ≤ (1 + η₁) * ((S.card : ℝ) * Real.log z) := by
      have := mul_le_mul_of_nonneg_left hlogL (Nat.cast_nonneg (α := ℝ) S.card); linarith
    have h2 : (1 + η₁) * ((S.card : ℝ) * Real.log z) ≤
        (1 + η₁) * ((1 + η₁) * (2 * landauK) * (lam * (L * A))) :=
      mul_le_mul_of_nonneg_left hSz (by positivity)
    have h3 : (1 + η₁) * ((1 + η₁) * (2 * landauK) * (lam * (L * A))) =
        (1 + η₁) ^ 2 * (1 - η / 2) * (c * A * L) := by
      have e : 2 * landauK * μ = c := by rw [hμ]; field_simp
      rw [hlam]; linear_combination (1 + η₁) ^ 2 * (1 - η / 2) * (L * A) * e
    have h4 : (1 + η₁) ^ 2 * (1 - η / 2) * (c * A * L) ≤ c * A * L :=
      mul_le_of_le_one_left (by positivity) hcomb
    linarith
  have hlabels : ∀ t ∈ S, 0 < t ∧ (t : ℝ) ≤ c * logThree X * Real.log X := by
    intro t ht
    have ht' := (mem_filter.mp ht).1
    obtain ⟨ht1, ht2⟩ := mem_Ico.mp ht'
    refine ⟨by omega, ?_⟩
    change (t : ℝ) ≤ c * A * L
    have : (t : ℝ) ≤ d := by exact_mod_cast ht2.le
    have : (d : ℝ) ≤ c * (L * A) :=
      hdle.trans ((mul_le_mul_of_nonneg_left hFle hlamp.le).trans
        (mul_le_mul_of_nonneg_right hlamc (by positivity)))
    nlinarith
  have hmod : Real.log (modulus z) ≤ Real.log X / 8 := by
    have := modulus_cost hcheb
    change Real.log (modulus z) ≤ L / 8
    linarith
  -- 4d < X.
  have hdX : 4 * d < X := by
    have hX : (0 : ℝ) < X := by
      by_contra h
      push Not at h
      have : (X : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg X)
      rw [hLdef, this, Real.log_zero] at hL1024
      linarith
    have h1 := log_square_room hX (by linarith)
    have h2 : (z : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hzpos.le (by linarith) 2
    have h3 : (4 * d : ℝ) < X := by
      have : (4 * d : ℝ) < (z : ℝ) ^ 2 := by exact_mod_cast hdz2
      linarith
    exact_mod_cast h3
  intro y
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ := hav y (modulus z) (modulus_odd z) hmod S hlabels hcard
  refine ⟨n, d, by omega, by omega, ?_, ?_⟩
  · have h1 : (1 - η) * μ * F ≤ lam * F - 1 := by
      have : 1 ≤ η / 2 * μ * F := by
        have h := mul_le_mul_of_nonneg_left hFL (show 0 ≤ η / 2 * μ by positivity)
        have h' : η / 2 * μ * L ≥ 2 := by
          rw [div_le_iff₀ (by positivity)] at hLeta; nlinarith
        linarith
      rw [hlam]; nlinarith
    linarith
  · intro s hs
    by_cases hsS : s ∈ S
    · obtain ⟨q, hq, hq1, hq2⟩ := hn4 s hsS
      exact once_obstruction hq hq1 hq2
    · exact survivors_obstruction (by omega) hn3 hs
        (by have := (mem_Ico.mp hs).2; omega) hsS

/-- **Theorem A** (`proof.md` §A.4; conditional on `LandauRamanujan`). If Chen's covering
statement `LinearCover c` holds with `c > 0`, then for every `η > 0` and all large `X`, every
interval `[y, y + X)` contains `n` and `d` with `y + d ≤ n`, `(n - d, n) ∩ B = ∅` and
`d ≥ (1 - η) · (c / (2K)) · F(X)`. -/
theorem reduction (hL : LandauRamanujan) {c : ℝ} (hc : 0 < c) (hcov : LinearCover c)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ y : ℕ, ∃ n d : ℕ, y + d ≤ n ∧ n < y + X ∧
      (1 - η) * (c / (2 * landauK)) * fullScale X ≤ d ∧ EmptyInterior n d := by
  set η' := min η (1 / 2)
  have hη' : 0 < η' := lt_min hη (by norm_num)
  have hcore := reduction_core hL hc hcov hη' (min_le_right _ _)
  have tA : Tendsto (fun X : ℕ => logThree X) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have tL : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hcore, tA.eventually (eventually_ge_atTop 0),
    tL.eventually (eventually_ge_atTop 0)] with X hX hA hL0 y
  obtain ⟨n, d, h1, h2, h3, h4⟩ := hX y
  refine ⟨n, d, h1, h2, le_trans ?_ h3, h4⟩
  have hF : 0 ≤ fullScale X := by unfold fullScale; positivity
  have hμ : 0 ≤ c / (2 * landauK) := by have := landauK_pos; positivity
  have : 1 - η ≤ 1 - η' := by have := min_le_left η (1 / 2); linarith
  have := mul_le_mul_of_nonneg_right this hμ
  exact mul_le_mul_of_nonneg_right this hF

end Erdos222Sharp
