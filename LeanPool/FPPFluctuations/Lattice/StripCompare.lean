/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Lattice.StripCompare.Comparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Strip and free passage times for endpoints on opposite faces at bounded slope. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem stripCompare_eventually_tail {c R₀ : ℝ} (hc : 0 < c) (hR₀ : 1 ≤ R₀) (p : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let R := R₀ * Real.log n ^ (4 : ℕ)
      1 ≤ Real.log n ∧
        (n : ℝ) ^ 4 * Real.exp (-Real.sqrt R) + (n : ℝ) ^ 2 * Real.exp (-(c * R)) +
          Real.exp (-(c * n)) ≤ 3 * (n : ℝ) ^ (-p) := by
  let q := max p 0 + 4
  have hq : 0 < q := by dsimp [q]; linarith only [le_max_right p 0]
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (max 1 (max q (q / c))),
    hsqrt.eventually_ge_atTop (2 * q / c), eventually_ge_atTop 2] with n hlogn hsqrtn hn
  let s := Real.log n
  let R := R₀ * s ^ (4 : ℕ)
  have hs : 1 ≤ s := (le_max_left _ _).trans hlogn
  have hs₀ : 0 ≤ s := by linarith
  have hsn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs₁ : q ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hlogn
  have hs₂ : q ≤ c * s := by
    have hh := ((le_max_right q (q / c)).trans (le_max_right 1 _)).trans hlogn
    linarith only [(div_le_iff₀ hc).mp hh]
  have hsR : s ^ 2 ≤ Real.sqrt R := by
    rw [← Real.sqrt_sq (sq_nonneg s)]
    apply Real.sqrt_le_sqrt
    dsimp [R]
    rw [← pow_mul]
    exact le_mul_of_one_le_left (by positivity) hR₀
  have hsR' : s ^ 2 ≤ R := by
    calc
      _ ≤ s ^ 4 := pow_le_pow_right₀ hs (by norm_num)
      _ ≤ R := le_mul_of_one_le_left (by positivity) hR₀
  have hR₁ : q * s ≤ Real.sqrt R := (mul_le_mul_of_nonneg_right hs₁ hs₀).trans (by simpa only
    [pow_two] using hsR)
  have hR₂ : q * s ≤ c * R := by
    calc
      _ ≤ c * s * s := mul_le_mul_of_nonneg_right hs₂ hs₀
      _ ≤ c * R := by rw [mul_assoc, ← pow_two]; exact mul_le_mul_of_nonneg_left hsR' hc.le
  have hR₃ : q * s ≤ c * n := by
    have hlogBound : s ≤ 2 * Real.sqrt n := by
      have hh := Real.log_le_rpow_div (Nat.cast_nonneg n) (ε := 1 / 2) (by norm_num)
      rw [← Real.sqrt_eq_rpow] at hh
      linarith only [hh]
    have hsc : 2 * q ≤ c * Real.sqrt n := by
      linarith only [(div_le_iff₀ hc).mp hsqrtn]
    calc
      _ ≤ q * (2 * Real.sqrt n) := mul_le_mul_of_nonneg_left hlogBound hq.le
      _ = (2 * q) * Real.sqrt n := by ring
      _ ≤ (c * Real.sqrt n) * Real.sqrt n := mul_le_mul_of_nonneg_right hsc (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_assoc, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg n)]
  have he {t : ℝ} (ht : q * s ≤ t) : Real.exp (-t) ≤ (n : ℝ) ^ (-q) := by
    rw [Real.rpow_def_of_pos hsn]
    apply Real.exp_le_exp.mpr
    change -t ≤ s * -q
    linarith only [ht]
  have hpq : 4 - q ≤ -p := by dsimp [q]; linarith only [le_max_left p 0]
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hterm (k : ℕ) (hk : k ≤ 4) {t : ℝ} (ht : q * s ≤ t) :
      (n : ℝ) ^ k * Real.exp (-t) ≤ (n : ℝ) ^ (-p) := by
    calc
      _ ≤ (n : ℝ) ^ k * (n : ℝ) ^ (-q) := mul_le_mul_of_nonneg_left (he ht) (by positivity)
      _ = (n : ℝ) ^ ((k : ℝ) + -q) := by rw [Real.rpow_add hsn, Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' (by
        have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast hk
        linarith only [hk', hpq])
  have ht₃ := hterm 0 (by decide) hR₃
  simp only [pow_zero, one_mul] at ht₃
  exact ⟨hs, by linarith only [hterm 4 le_rfl hR₁, hterm 2 (by decide) hR₂, ht₃]⟩

/-- **Strip versus free passage times** (intrinsic.tex eq. `strip` l.176–180, regularity.tex eq.
`free`
l.164–168; proof power.tex l.265–270), for endpoints on the two faces of the strip `[a, a+n] × ℤ` at
slope at most `L`, conditional on `μ|_{S¹} ∈ C^{1,α}` and strict convexity: outside probability
`C_p n^{−p}` for every `p`, `d ≤ T + C (log n)^C`. -/
theorem measure_stripTime_gt_passageTime_add_le_of_isC1HolderOnCircle (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hW : AssumptionW 1 F) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hC1 : IsC1HolderOnCircle μ α) (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, ∃ Cp : ℝ, 0 < Cp ∧ ∀ n : ℕ, 2 ≤ n → ∀ a i z : ℤ,
      |(z : ℝ) - i| ≤ L * n →
        P {ω | (passageTime ω (vtx a i) (vtx (a + n) z) : ℝ≥0∞) +
              ENNReal.ofReal (C * Real.log n ^ C) <
            stripTime a (a + n) ω (vtx a i) (vtx (a + n) z)} ≤
          ENNReal.ofReal (Cp * (n : ℝ) ^ (-p)) := by
  obtain ⟨R₀, A, D, c, hR₀, hA, hD, hc, hcomp⟩ :=
    exists_stripCompare_measure_add_radius_le F hW P hP μ hμ hS hα hα₁ hC1 L hL
  let C := max 4 (A * R₀)
  refine ⟨C, (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _), fun p => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (stripCompare_eventually_tail hc hR₀ p)
  let N' := max N 2
  let Cp := 3 * D + (N' : ℝ) ^ max p 0
  have hCp : 0 < Cp := by dsimp [Cp]; positivity
  refine ⟨Cp, hCp, fun n hn a i z hs => ?_⟩
  by_cases hnN : N' ≤ n
  · obtain ⟨hlog, hprob⟩ := hN n ((le_max_left _ _).trans hnN)
    let R := R₀ * Real.log n ^ (4 : ℕ)
    have hR : R₀ ≤ R := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hlog)
    have hcut : A * R ≤ C * Real.log n ^ C := by
      dsimp [R]
      rw [← mul_assoc, ← Real.rpow_natCast]
      apply mul_le_mul (le_max_right _ _) _ (by positivity) (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hlog
      exact le_max_left _ _
    refine (measure_mono ?_).trans ((hcomp R hR n hn a i z hs).trans (ENNReal.ofReal_le_ofReal ?_))
    · intro ω hω
      exact (add_le_add_right (ENNReal.ofReal_le_ofReal hcut) _).trans_lt hω
    · calc
        _ ≤ D * (3 * (n : ℝ) ^ (-p)) := mul_le_mul_of_nonneg_left hprob hD.le
        _ = 3 * D * (n : ℝ) ^ (-p) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hn₀ : (0 : ℝ) < n := by linarith
    have hnmax : (n : ℝ) ≤ N' := by exact_mod_cast (le_of_lt (lt_of_not_ge hnN))
    have hpow : (n : ℝ) ^ p ≤ Cp :=
      (Real.rpow_le_rpow_of_exponent_le hn' (le_max_left _ _)).trans
        ((Real.rpow_le_rpow hn₀.le hnmax (le_max_right _ _)).trans (le_add_of_nonneg_left (by
        positivity)))
    have h₁ : 1 ≤ Cp * (n : ℝ) ^ (-p) := by
      rw [Real.rpow_neg hn₀.le, ← div_eq_mul_inv]
      exact (one_le_div (Real.rpow_pos_of_pos hn₀ p)).mpr hpow
    exact prob_le_one.trans (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h₁)

end FPPLattice

end
