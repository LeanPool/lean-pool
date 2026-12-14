/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Exp.Defs
public import LeanPool.FPPFluctuations.Ratio.Core.Cells
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Ratio.Fixed
import LeanPool.FPPFluctuations.Ratio.Cells
import LeanPool.FPPFluctuations.Arr.Limit
import LeanPool.FPPFluctuations.Negative.Final

/-!
# Proposition `ratio` (growth.tex l.313–353), unconditional

Assembly of the twins of `Ratio/Fixed.lean` with RATIO-1a, the limit interface of Lemma `arr`, and
Lemma `negative`.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter ProbabilityTheory
open FPPFluctuations.Arr FPPFluctuations.Exp FPPFluctuations.Record FPPFluctuations.Strip
open scoped ENNReal Topology

namespace FPPFluctuations.Ratio

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- The variance bound of l.344 with `n = ⌈4/a⌉` limit steps: `Var 𝒟_{0,1}(0,0) ≤ C n log²(2+n) B²`,
with `C` depending only on the deterministic bounds (cells at reference length `s`, independence of
the steps, Efron–Stein on the limit steps, measurable minimizing list: R1-04, R3-03). -/
theorem variance_le_of_isArrLimit_ratio (m M : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L s : ℕ → ℝ) (a B : ℝ)
    (μ : ProbabilityMeasure FieldArray), IsRecordSeq X L → (∀ k, 1 ≤ s k ∧ s k ≤ L k) →
      Tendsto (fun k => s k / L k) atTop (𝓝 a) → 0 < a → a ≤ 1 →
      Tendsto (fun k => envelope X (s k) / envelope X (L k)) atTop (𝓝 B) → IsArrLimit X L μ →
        variance (fun ζ : FieldArray => ζ unitPair (0, 0)) (μ : Measure FieldArray) ≤
          C * (⌈4 / a⌉₊ : ℝ) * Real.log (2 + ⌈4 / a⌉₊) ^ 2 * B ^ 2 :=
  variance_le_of_isArrLimit_ratio_of_cells_and_arrLimit m M
  (lintegral_exp_cellSup_le_of_isArrLimit_ratio m M) (ArrLimit.iIndepFun_steps m M)
  (ArrLimit.ae_isComposable m M) (ArrLimit.map_eval_sub_kin m M)

/-- **(fixed)**, l.324–328: `1 ≤ C B a^{−1/2} log(2/a)` with a constant independent of `a` and of
the sequence. -/
theorem fixed_ratio (m M : ℝ) (X : Setting.{u} 1) (h1 : X.IsNormalized) (h2 : 0 < m)
    (h3 : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L s : ℕ → ℝ) (a B : ℝ), IsRecordSeq X L → (∀ k, 1 ≤ s k ∧ s k ≤ L k) →
      Tendsto (fun k => s k / L k) atTop (𝓝 a) → 0 < a → a ≤ 1 →
      Tendsto (fun k => envelope X (s k) / envelope X (L k)) atTop (𝓝 B) →
        1 ≤ C * B * a ^ (-(1 / 2 : ℝ)) * Real.log (2 / a) :=
  fixed_ratio_of_cells_and_arrLimit_and_variance m M (lintegral_exp_cellSup_le_of_isArrLimit_ratio m
  M) (ArrLimit.iIndepFun_steps m M) (ArrLimit.ae_isComposable m M) (ArrLimit.map_eval_sub_kin m M)
  (ArrLimit.exists_isArrLimit m M) (Negative.variance_ge_of_isArrLimit m M) X h1 h2 h3

/-- **Proposition `ratio`**, the upper bound of (growth) with `β = 7/10` (G-ratio; the name and
spelling of the SEC4 placeholder). -/
theorem envelope_growth (m M : ℝ) (X : Setting.{u} 1) (h1 : X.IsNormalized) (h2 : 0 < m)
    (h3 : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) : ∃ C : ℝ, 0 < C ∧ EnvelopeGrowth X C :=
  envelope_growth_of_cells_and_arrLimit_and_variance m M
  (lintegral_exp_cellSup_le_of_isArrLimit_ratio m M) (ArrLimit.iIndepFun_steps m M)
  (ArrLimit.ae_isComposable m M) (ArrLimit.map_eval_sub_kin m M) (ArrLimit.exists_isArrLimit m M)
  (Negative.variance_ge_of_isArrLimit m M) X h1 h2 h3

end FPPFluctuations.Ratio
