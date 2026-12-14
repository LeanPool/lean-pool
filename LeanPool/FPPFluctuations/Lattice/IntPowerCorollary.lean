/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Lattice.IntPowerScale
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The intrinsic power corollary

The conditional forward and converse variance comparisons from `intrinsic.tex`,
lines 127–133 and 636–638, use the intrinsic main estimate at integer lengths.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance

/-- Two-sided bounds on the second difference give the corresponding variance power law. -/
theorem int_evariance_passageTime_asymp_of_secondDiff_of_intrinsic_main (F : Measure ℝ≥0)
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1))
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (hmain :
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
          AEMeasurable (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
          ENNReal.ofReal ((c * scaleR μ n t) ^ 2) ≤
              evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
          evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ≤
              ENNReal.ofReal ((C * scaleR μ n t) ^ 2) ∧
          (∀ x : ℝ, 1 ≤ x →
            P {ω | C * x ^ 2 * scaleR μ n t <
                |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
              ENNReal.ofReal (Real.exp (-x))) ∧
          ENNReal.ofReal c ≤
            P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
                n * slopeCost μ t - c * scaleR μ n t})
    (p a b u₀ : ℝ)
    (hp : 1 < p) (ha : 0 < a) (hb : 0 < b) (hu₀ : 0 < u₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ t : ℝ, |t| ≤ 1 →
      (∀ u : ℝ, 0 < u → u ≤ u₀ → a * u ^ p ≤ secondDiff μ t u ∧ secondDiff μ t u ≤ b * u ^ p) →
      ∀ n : ℕ, n₀ ≤ n →
        ENNReal.ofReal ((c * (n : ℝ) ^ ((p - 1) / (2 * p - 1))) ^ 2) ≤
            evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
          evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ≤
            ENNReal.ofReal ((C * (n : ℝ) ^ ((p - 1) / (2 * p - 1))) ^ 2) := by
  obtain ⟨cMain, CMain, hcMain, hCMain, nMain, hbounds⟩ := hmain
  obtain ⟨cScale, CScale, sScale, hcScale, hCScale, hsScale, hscale⟩ :=
    int_scaleR_rpow_bounds μ hp ha hb hu₀
  refine ⟨cMain * cScale, CMain * CScale, mul_pos hcMain hcScale, mul_pos hCMain hCScale,
    max nMain ⌈sScale⌉₊, ?_⟩
  intro t ht hdiff n hn
  have hnMain : nMain ≤ n := (le_max_left ..).trans hn
  have hnScale : sScale ≤ (n : ℝ) :=
    (Nat.le_ceil sScale).trans (Nat.cast_le.mpr ((le_max_right ..).trans hn))
  have hnPos : (0 : ℝ) < n := zero_lt_one.trans_le (hsScale.trans hnScale)
  obtain ⟨hScaleLower, hScaleUpper⟩ := hscale t ht hdiff n hnScale
  obtain ⟨_, hMainLower, hMainUpper, _⟩ := hbounds t ht n hnMain
  have hpow : 0 ≤ (n : ℝ) ^ ((p - 1) / (2 * p - 1)) := Real.rpow_nonneg hnPos.le _
  have hRadius := (Provider.scaleR_spec μ hnPos t).1
  constructor
  · refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
      (mul_nonneg (mul_pos hcMain hcScale).le hpow) ?_ 2)).trans hMainLower
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hScaleLower hcMain.le
  · refine hMainUpper.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
      (mul_nonneg hCMain.le hRadius.le) ?_ 2))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hScaleUpper hCMain.le

/-- A one-third upper bound on the standard-deviation scale forces quadratic curvature. -/
theorem int_secondDiff_ge_of_evariance_le_of_intrinsic_main (F : Measure ℝ≥0)
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1))
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (hmain :
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
          AEMeasurable (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
          ENNReal.ofReal ((c * scaleR μ n t) ^ 2) ≤
              evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
          evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ≤
              ENNReal.ofReal ((C * scaleR μ n t) ^ 2) ∧
          (∀ x : ℝ, 1 ≤ x →
            P {ω | C * x ^ 2 * scaleR μ n t <
                |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
              ENNReal.ofReal (Real.exp (-x))) ∧
          ENNReal.ofReal c ≤
            P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
                n * slopeCost μ t - c * scaleR μ n t})
    (C : ℝ) (n₀ : ℕ) :
    ∃ c u₀ : ℝ, 0 < c ∧ 0 < u₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
      (∀ n : ℕ, n₀ ≤ n →
        evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ≤
          ENNReal.ofReal ((C * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2)) →
      ∀ u : ℝ, 0 < u → u ≤ u₀ → c * u ^ 2 ≤ secondDiff μ t u := by
  obtain ⟨cMain, _, hcMain, _, nMain, hbounds⟩ := hmain
  let N := max 1 (max n₀ nMain)
  let K := max 1 |C|
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left ..)
  have hcoefficient : 0 < K / cMain := div_pos hK hcMain
  obtain ⟨c, u₀, hc, hu₀, hinverse⟩ :=
    int_secondDiff_quadratic_of_scaleR_le μ (s₀ := (N : ℝ))
      (mul_pos hcoefficient (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 3)))
  refine ⟨c, u₀, hc, hu₀, ?_⟩
  intro t ht hvariance
  apply hinverse t ht
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast (le_max_left 1 (max n₀ nMain))
  have hnat (n : ℕ) (hn : N ≤ n) : scaleR μ n t ≤ (K / cMain) * (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hn₀ : n₀ ≤ n := (le_max_left n₀ nMain).trans ((le_max_right ..).trans hn)
    have hnMain : nMain ≤ n := (le_max_right n₀ nMain).trans ((le_max_right ..).trans hn)
    have hnPos : 0 < (n : ℝ) := zero_lt_one.trans_le (hN.trans (Nat.cast_le.mpr hn))
    have hpow : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hnPos.le _
    have hRadius := (Provider.scaleR_spec μ hnPos t).1
    have hLower := (hbounds t ht n hnMain).2.1
    have hsquare := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp (hLower.trans (hvariance n hn₀))
    have habs : (cMain * scaleR μ n t) ^ 2 ≤ (|C| * (n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
      simpa only [mul_pow, sq_abs] using hsquare
    have hlinear := (sq_le_sq₀ (mul_nonneg hcMain.le hRadius.le)
      (mul_nonneg (abs_nonneg C) hpow)).mp habs
    have hbound := hlinear.trans (mul_le_mul_of_nonneg_right (le_max_right 1 |C|) hpow)
    rw [div_mul_eq_mul_div, le_div_iff₀ hcMain]
    exact (mul_comm _ _).le.trans hbound
  intro s hs
  have hs₁ := hN.trans hs
  have hsPos := zero_lt_one.trans_le hs₁
  have hceil : s ≤ (⌈s⌉₊ : ℝ) := Nat.le_ceil s
  have hn : N ≤ ⌈s⌉₊ := Nat.cast_le.mp (hs.trans hceil)
  have hceil_upper : (⌈s⌉₊ : ℝ) ≤ 2 * s :=
    (Nat.ceil_lt_add_one hsPos.le).le.trans (by linarith only [hs₁])
  calc
    scaleR μ s t ≤ scaleR μ ⌈s⌉₊ t := scaleR_mono μ hsPos hceil t
    _ ≤ (K / cMain) * (⌈s⌉₊ : ℝ) ^ (1 / 3 : ℝ) := hnat _ hn
    _ ≤ (K / cMain) * (2 * s) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hceil_upper (by norm_num))
        hcoefficient.le
    _ = ((K / cMain) * (2 : ℝ) ^ (1 / 3 : ℝ)) * s ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hsPos.le, mul_assoc]

end FPPLattice

end
