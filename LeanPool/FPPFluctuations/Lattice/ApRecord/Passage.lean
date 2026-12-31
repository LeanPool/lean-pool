/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ApRecord.Defs
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.Curv
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice

/-!
# Passage-time bounds for the aperture trial

Uniform concentration and the nonrandom error give a bound centered at the
slope cost. This supplies both the initial admissible parameter and the upper
bound on a threshold with a large tail probability.
-/

public section

namespace FPPLattice

open MeasureTheory Set CurvatureVariance CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal

private theorem aperture_norm_point_vtx_le (n : ℕ) (y : ℤ)
    (hy : |(y : ℝ)| ≤ 2 * n) : ‖point (vtx n y)‖ ≤ 3 * n := by
  have hsq : ‖point (vtx n y)‖ ^ 2 = (n : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
    rw [norm_point_sq, PiLp.norm_sq_eq_of_L2]
    simp [vtx, transversePoint, Real.norm_eq_abs, sq_abs]
  have hysq : (y : ℝ) ^ 2 ≤ (2 * n) ^ 2 := by
    rw [← sq_abs (y : ℝ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  nlinarith only [hsq, hysq, hn, norm_nonneg (point (vtx n y))]

private theorem aperture_log_one_le {u : ℝ} (hu : 1 ≤ u) : 1 ≤ Real.log (2 + u) := by
  have hratio : 1 ≤ 2 * (1 + u) / (1 + u + 2) :=
    (le_div_iff₀ (by linarith)).2 (by linarith)
  simpa only [show 1 + (1 + u) = 2 + u by ring] using
    hratio.trans (Real.le_log_one_add_of_nonneg (show 0 ≤ 1 + u by linarith))

private theorem aperture_measure_abs_sub_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n →
        ∀ x : ℝ, 1 ≤ x →
          P {ω | C * (Real.sqrt n * Real.log (2 + n) + Real.sqrt (n * x) + x) <
            |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
              ENNReal.ofReal (Real.exp (-x)) := by
  obtain ⟨A, hA, hconc⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨B, hB, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  refine ⟨2 * A + 4 * B, by positivity, fun P _ hP μ hμ n hn y hy x hx => ?_⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hx0 : 0 ≤ x := by linarith
  have hv : (0 : Vertex 1) ≠ vtx n y := by
    intro he
    have hz : (0 : ℤ) = n := congrArg Prod.fst he
    have hz' : n = 0 := by exact_mod_cast hz.symm
    omega
  let r := ‖point (vtx n y) - point (0 : Vertex 1)‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr : r ≤ 3 * n := by
    simpa only [r, point_zero, sub_zero] using aperture_norm_point_vtx_le n y hy
  have hlog : Real.log (2 + r) ≤ 2 * Real.log (2 + n) := by
    calc
      _ ≤ Real.log ((2 + (n : ℝ)) ^ 2) :=
        Real.log_le_log (by linarith) (by nlinarith only [hr, hn', sq_nonneg (n : ℝ)])
      _ = _ := by rw [Real.log_pow]; norm_num
  have hlogs : 0 ≤ Real.log (2 + r) := Real.log_nonneg (by linarith)
  have hsqrt {u : ℝ} (hu : 0 ≤ u) : Real.sqrt (r * u) ≤ 2 * Real.sqrt (n * u) := by
    calc
      _ ≤ Real.sqrt (4 * (n * u)) :=
        Real.sqrt_le_sqrt (by
          nlinarith only [mul_le_mul_of_nonneg_right hr hu, mul_nonneg hn0 hu])
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
          exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)]
  have hsqrtn : Real.sqrt r ≤ 2 * Real.sqrt n := by simpa only [mul_one] using hsqrt zero_le_one
  let m := ∫ ω, (passageTime ω 0 (vtx n y) : ℝ) ∂P
  let g := (n : ℝ) * slopeCost μ ((y : ℝ) / n)
  obtain ⟨hlo, hhi⟩ := hmean P hP μ hμ 0 (vtx n y) hv
  rw [point_zero, sub_zero, norm_point_vtx_eq_mul_slopeCost μ n hn y] at hlo
  change g ≤ m at hlo
  have hhi' : m ≤ g + B * Real.sqrt r * Real.log (2 + r) := by
    change m ≤ μ.val (point (vtx n y) - point 0) + B * Real.sqrt r * Real.log (2 + r) at hhi
    simpa only [g, point_zero, sub_zero, norm_point_vtx_eq_mul_slopeCost μ n hn y] using hhi
  have hmean' : |m - g| ≤ 4 * B * (Real.sqrt n * Real.log (2 + n)) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    calc
      _ ≤ B * (Real.sqrt r * Real.log (2 + r)) := by linarith only [hhi']
      _ ≤ B * ((2 * Real.sqrt n) * (2 * Real.log (2 + n))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hsqrtn hlog hlogs (by positivity)) hB.le
      _ = _ := by ring
  have hconc' : A * (Real.sqrt (r * x) + x) ≤ 2 * A * (Real.sqrt (n * x) + x) := by
    have h := mul_le_mul_of_nonneg_left (add_le_add_right (hsqrt hx0) x) hA.le
    nlinarith only [h, mul_nonneg hA.le hx0]
  have hbase0 : 0 ≤ Real.sqrt n * Real.log (2 + n) :=
    mul_nonneg (Real.sqrt_nonneg _) ((by norm_num : (0 : ℝ) ≤ 1).trans (aperture_log_one_le hn'))
  have hfluct0 : 0 ≤ Real.sqrt (n * x) + x := add_nonneg (Real.sqrt_nonneg _) hx0
  have hthreshold :
      2 * A * (Real.sqrt (n * x) + x) + 4 * B * (Real.sqrt n * Real.log (2 + n)) ≤
        (2 * A + 4 * B) * (Real.sqrt n * Real.log (2 + n) + Real.sqrt (n * x) + x) := by
    nlinarith only [mul_nonneg hA.le hbase0, mul_nonneg hB.le hfluct0]
  refine (measure_mono ?_).trans (hconc P hP 0 (vtx n y) hv x hx)
  intro ω hω
  change (2 * A + 4 * B) * (Real.sqrt n * Real.log (2 + n) + Real.sqrt (n * x) + x) <
    |(passageTime ω 0 (vtx n y) : ℝ) - g| at hω
  change A * (Real.sqrt (r * x) + x) < |(passageTime ω 0 (vtx n y) : ℝ) - m|
  have htri := abs_sub_le (passageTime ω 0 (vtx n y) : ℝ) m g
  linarith only [hω, htri, hmean', hconc', hthreshold]

/-- "By (basic), `a(s) ≤ C s^{1/6} log(2 + s)`" (l.323). -/
theorem exists_apertureA_le (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hW : AssumptionW 1 F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ t₀ : ℝ, ∀ s : ℕ, 1 ≤ s →
        IsApertureAdmissible P μ t₀ s (C * (s : ℝ) ^ ((1 : ℝ) / 6) * Real.log (2 + s)) := by
  obtain ⟨K, hK, htail⟩ := aperture_measure_abs_sub_le F hW
  let C := max 1 (3 * K)
  have hC : 1 ≤ C := le_max_left _ _
  have hKC : 3 * K ≤ C := le_max_right _ _
  refine ⟨C, by linarith, fun P _ hP μ hμ t₀ s hs => ?_⟩
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hs0 : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
  have hl := aperture_log_one_le hs'
  have ha : 1 ≤ C * (s : ℝ) ^ ((1 : ℝ) / 6) * Real.log (2 + s) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hs' (by norm_num))) hl
  refine ⟨ha, fun y hy x hx => (measure_mono ?_).trans (htail P hP μ hμ s hs y hy x hx)⟩
  have hx0 : 0 ≤ x := by linarith
  have hroot : 1 ≤ Real.sqrt s := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hs'
  have hsx : Real.sqrt (s * x) ≤ Real.sqrt s * x := by
    rw [Real.sqrt_mul hs0]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_iff.mpr ⟨hx0, by nlinarith only [mul_nonneg hx0 (sub_nonneg.mpr hx)]⟩
  let b := Real.sqrt s * Real.log (2 + s)
  have hb : Real.sqrt s ≤ b := by
    dsimp [b]
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hl
  have hbx : b ≤ b * x := le_mul_of_one_le_right (by linarith only [hroot, hb]) hx
  have hsxb : Real.sqrt s * x ≤ b * x := mul_le_mul_of_nonneg_right hb hx0
  have hxb : x ≤ Real.sqrt s * x := le_mul_of_one_le_left hx0 hroot
  have hsum : b + Real.sqrt (s * x) + x ≤ 3 * (b * x) :=
    by linarith only [hbx, hsxb, hsx, hxb]
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  refine lt_of_le_of_lt ?_ hω
  let z := C * (s : ℝ) ^ ((1 : ℝ) / 6) * Real.log (2 + s) * x
  have hz : 0 ≤ z := mul_nonneg (by linarith only [ha]) hx0
  change K * (b + Real.sqrt (s * x) + x) ≤ apertureQ t₀ s ((y : ℝ) / s) z
  have heq : (s : ℝ) ^ ((1 : ℝ) / 3) * (s : ℝ) ^ ((1 : ℝ) / 6) = Real.sqrt s := by
    rw [← Real.rpow_add (by linarith only [hs'] : 0 < (s : ℝ)), Real.sqrt_eq_rpow]
    norm_num
  calc
    _ ≤ K * (3 * (b * x)) := mul_le_mul_of_nonneg_left hsum hK.le
    _ = (3 * K) * (b * x) := by ring
    _ ≤ C * (b * x) := mul_le_mul_of_nonneg_right hKC
      (mul_nonneg (by linarith only [hroot, hb]) hx0)
    _ = (s : ℝ) ^ ((1 : ℝ) / 3) * z := by
      dsimp [z, b]
      rw [← heq]
      ring
    _ ≤ _ := le_add_of_nonneg_right (by
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hz _))

/-- **Lemma `sizes`**, probabilistic part (aperture.tex l.347–349): a failure at level `c₀Q` with
probability above `e^{−x}` forces `Q ≤ C(√n log(2+n) + √(nx) + x)`. -/
theorem exists_measure_le_of_lt (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hW : AssumptionW 1 F)
    (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n →
        ∀ x Q : ℝ, 1 ≤ x →
          C * (Real.sqrt n * Real.log (2 + n) + Real.sqrt (n * x) + x) < Q →
            P {ω | c₀ * Q < |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
              ENNReal.ofReal (Real.exp (-x)) := by
  obtain ⟨K, hK, htail⟩ := aperture_measure_abs_sub_le F hW
  refine ⟨K / c₀, div_pos hK hc₀, fun P _ hP μ hμ n hn y hy x Q hx hQ => ?_⟩
  refine (measure_mono ?_).trans (htail P hP μ hμ n hn y hy x hx)
  intro ω hω
  rw [div_mul_eq_mul_div, div_lt_iff₀ hc₀, mul_comm Q c₀] at hQ
  exact hQ.trans (show c₀ * Q < _ from hω)

end FPPLattice
