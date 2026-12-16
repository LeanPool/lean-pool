/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
import LeanPool.FPPFluctuations.Curvature.Identity.Ends.Probability
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Polynomial windows and logarithmic errors for the whole-interval tests. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Ignoring finitely many size indices preserves a uniform overwhelming-probability estimate. -/
theorem whole_holdsWOP_of_large {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ι → ℕ} (hk : ∀ i, 2 ≤ k i) (k₀ : ℕ)
    {A B : ι → Set Ω} (hA : HoldsWOP P (fun i => k i ^ 20) A)
    (hAB : ∀ i, k₀ ≤ k i → A i ⊆ B i) : HoldsWOP P (fun i => k i ^ 20) B := by
  intro D hD
  obtain ⟨C, hC, h⟩ := hA D hD
  let M := max C (((k₀ : ℝ) ^ 20) ^ D)
  refine ⟨M, hC.trans_le (le_max_left ..), fun i => ?_⟩
  have hn : 0 < (k i : ℝ) ^ 20 := pow_pos (by exact_mod_cast (show 0 < k i by have := hk i; omega))
    20
  by_cases hki : k₀ ≤ k i
  · refine (measure_mono (compl_subset_compl.mpr (hAB i hki))).trans ((h i).trans ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · have hsize : (k i : ℝ) ^ 20 ≤ (k₀ : ℝ) ^ 20 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast le_of_not_ge hki) _
    have hbound : ((k i : ℝ) ^ 20) ^ D ≤ M :=
      (Real.rpow_le_rpow hn.le hsize hD.le).trans (le_max_right ..)
    have htriv : 1 ≤ M * ((k i : ℝ) ^ 20) ^ (-D) := by
      rw [Real.rpow_neg hn.le, ← div_eq_mul_inv]
      exact (one_le_div (Real.rpow_pos_of_pos hn D)).mpr hbound
    rw [Nat.cast_pow]
    exact (prob_le_one : P (B i)ᶜ ≤ 1).trans (by simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_le_ofReal htriv))

/-- A fixed polylogarithm is smaller than any positive power of the size. -/
theorem whole_eventually_log_le_power (D A α : ℝ) (hD : 0 ≤ D) (hα : 0 < α) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, D * Real.log ((k : ℝ) ^ 20) ^ A ≤ ((k : ℝ) ^ 20) ^ α := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop A hα).bound
    (show 0 < (1 + D)⁻¹ by positivity)
  have hpow : Tendsto (fun k : ℕ => (k : ℝ) ^ 20) atTop atTop := by
    have hh := (tendsto_rpow_atTop (show (0 : ℝ) < ((20 : ℕ) : ℝ) by norm_num)).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Real.rpow_natCast] using hh
  have hh : ∀ᶠ n : ℝ in atTop, D * Real.log n ^ A ≤ n ^ α := by
    filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with n hs hn
    have hl := Real.log_nonneg hn
    have hn' : 0 ≤ n := zero_le_one.trans hn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn' _)] at hs
    calc
      _ ≤ D * ((1 + D)⁻¹ * n ^ α) := mul_le_mul_of_nonneg_left hs hD
      _ = (D / (1 + D)) * n ^ α := by rw [div_eq_mul_inv, mul_assoc]
      _ ≤ n ^ α := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by
        linarith))
  exact eventually_atTop.mp (hpow.eventually hh)

/-- Once the full-scale height is bounded polynomially, every normalized test error is
polylogarithmic at the tested lengths. -/
theorem whole_error_at_scale (μ : PtNorm 1) (t h : ℝ) {T B n r l : ℝ}
    (hT : 0 < T) (hn : 1 ≤ Real.log n) (hn' : 1 ≤ n)
    (hl : 0 < l) (hr₀ : 0 < r) (hr : r / l ≤ 4 * n ^ 2)
    {x y : Vertex 1} (hx : |lineOffset t h x| ≤ n * scaleW μ r t)
    (hy : |lineOffset t h y| ≤ n * scaleW μ r t) :
    testError μ t h T (Real.log n ^ B) r l x y ≤
      (T * (6 + Real.log 6 + Real.log 10) ^ T * Real.log n ^ (max B 1 * T)) * scaleR μ l t := by
  let Q := scaleR μ l t
  let W := scaleW μ l t
  have hQ : 0 < Q := (FPPLattice.Provider.scaleR_spec μ hl t).1
  have hW : 0 < W := sq_pos_of_pos hQ
  have hW' : scaleW μ r t ≤ 4 * n ^ 2 * W := by
    rcases le_total l r with hlr | hrl
    · have hratio := pow_le_pow_left₀ (FPPLattice.Provider.scaleR_spec μ hr₀ t).1.le
        (scaleR_le_sqrt_mul μ hl hlr t) 2
      rw [mul_pow, Real.sq_sqrt (div_nonneg hr₀.le hl.le)] at hratio
      exact hratio.trans (mul_le_mul_of_nonneg_right hr hW.le)
    · have hratio := pow_le_pow_left₀ (FPPLattice.Provider.scaleR_spec μ hr₀ t).1.le
        (scaleR_mono μ hr₀ hrl t) 2
      exact hratio.trans (le_mul_of_one_le_left hW.le
        (one_le_pow₀ hn' (n := 2) |>.trans (by nlinarith only [one_le_pow₀ hn' (n := 2)])))
  have hp : profileH μ t h l x y ≤ 10 * n ^ 3 := by
    unfold profileH
    have hx' := hx.trans (mul_le_mul_of_nonneg_left hW' (zero_le_one.trans hn'))
    have hy' := hy.trans (mul_le_mul_of_nonneg_left hW' (zero_le_one.trans hn'))
    have hh : (|lineOffset t h x| + |lineOffset t h y|) / W ≤ 8 * n ^ 3 := by
      apply (div_le_iff₀ hW).mpr
      calc
        _ ≤ n * (4 * n ^ 2 * W) + n * (4 * n ^ 2 * W) := add_le_add hx' hy'
        _ = _ := by ring
    linarith only [hh, one_le_pow₀ hn' (n := 3)]
  have hp₀ : 1 ≤ profileH μ t h l x y := by
    unfold profileH
    have hh : 0 ≤ (|lineOffset t h x| + |lineOffset t h y|) / W := by positivity
    linarith only [hh]
  have hlogP := Real.log_le_log (zero_lt_one.trans_le hp₀) hp
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlogP
  have hlen : 2 + r / l ≤ 6 * n ^ 2 := by linarith only [hr, one_le_pow₀ hn' (n := 2)]
  have hlen₀ : 1 ≤ 2 + r / l := by
    have hh : 0 ≤ r / l := div_nonneg hr₀.le hl.le
    linarith only [hh]
  have hlogL := Real.log_le_log (zero_lt_one.trans_le hlen₀) hlen
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlogL
  norm_num only [Nat.cast_ofNat] at hlogL hlogP
  let X := Real.log n ^ max B 1
  have hX : 1 ≤ X := Real.one_le_rpow hn (zero_le_one.trans (le_max_right ..))
  have hXB : Real.log n ^ B ≤ X := Real.rpow_le_rpow_of_exponent_le hn (le_max_left ..)
  have hXn : Real.log n ≤ X := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn (le_max_right B 1)
  have hconst : 0 ≤ Real.log 6 + Real.log 10 := add_nonneg
    (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  have hsum : Real.log n ^ B + Real.log (2 + r / l) + Real.log (profileH μ t h l x y) ≤
      (6 + Real.log 6 + Real.log 10) * X := by
    nlinarith only [hlogL, hlogP, hXB, hXn,
      mul_nonneg hconst (sub_nonneg.mpr hX)]
  have hnon : 0 ≤ Real.log n ^ B + Real.log (2 + r / l) + Real.log (profileH μ t h l x y) :=
    add_nonneg (add_nonneg (by positivity) (Real.log_nonneg hlen₀)) (Real.log_nonneg hp₀)
  have hb := Real.rpow_le_rpow hnon hsum hT.le
  rw [Real.mul_rpow (by linarith only [hconst]) (zero_le_one.trans hX)] at hb
  dsimp only [X] at hb
  rw [← Real.rpow_mul (zero_le_one.trans hn)] at hb
  unfold testError
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hT.le) hQ.le).trans_eq (by ring)

end FPPCurvature
