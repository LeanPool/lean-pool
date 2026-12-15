/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Negative.Main
import LeanPool.FPPFluctuations.Arr.Limit

/-!
# Lemma `negative` (growth.tex l.297–311), unconditional

Assembly of the `_of_arr` twins of `Negative/Main.lean` with the limit interface of Lemma `arr`
(`Arr/Limit.lean`).
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory ProbabilityTheory Filter Set
open FPPFluctuations.Arr FPPFluctuations.Record
open scoped ENNReal Topology

namespace FPPFluctuations.Negative

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- The core of the proof of Lemma `negative` (l.305–310): no limit of Lemma `arr` has a
nonnegative corrected unit field (with (unity) giving positivity on a square, (pressure) with cell
width `d` and duration `k`, composition and independence of the `k` unit steps). -/
theorem false_of_ae_kin_le_of_isArrLimit (m M : ℝ) (X : Setting.{u} 1) (h1 : X.IsNormalized)
    (h2 : 0 < m) (h3 : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {L : ℕ → ℝ} (h4 : IsRecordSeq X L)
    {μ : ProbabilityMeasure FieldArray} (h5 : IsArrLimit X L μ)
    (hnn : ∀ᵐ ζ ∂(μ : Measure FieldArray), ∀ x y : ℝ, kin 1 x y ≤ ζ unitPair (x, y)) : False :=
  false_of_ae_kin_le_of_isArrLimit_of_arr ArrLimit.map_timeShift ArrLimit.ae_isComposable
  ArrLimit.iIndepFun_steps ArrLimit.unity ArrLimit.pressure m M X h1 h2 h3 h4 h5 hnn

/-- **Lemma `negative`**, (neg), l.297–299: at all sufficiently large records,
`P(T_L ≤ L − c_* R(L)) ≥ p_*` with constants independent of `L`. -/
theorem neg_of_record (m M : ℝ) (X : Setting.{u} 1) (h1 : X.IsNormalized) (h2 : 0 < m)
    (h3 : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) :
    ∃ c p L₀ : ℝ, 0 < c ∧ 0 < p ∧ ∀ L : ℝ, L₀ ≤ L → IsRecord X L →
      ENNReal.ofReal p ≤ X.P {ω | X.TRV L ω ≤ L - c * envelope X L} :=
  neg_of_record_of_arr ArrLimit.exists_isArrLimit ArrLimit.map_timeShift ArrLimit.ae_isComposable
  ArrLimit.iIndepFun_steps ArrLimit.map_eval_sub_kin ArrLimit.unity ArrLimit.pressure m M X h1 h2 h3

/-- **Lemma `negative`**, last sentence (l.301, l.311): every limit of Lemma `arr` has
`Var 𝒟_{0,1}(0,0) ≥ c₁ > 0`, uniformly. -/
theorem variance_ge_of_isArrLimit (m M : ℝ) (X : Setting.{u} 1) (h1 : X.IsNormalized) (h2 : 0 < m)
    (h3 : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (L : ℕ → ℝ) (μ : ProbabilityMeasure FieldArray), IsRecordSeq X L →
      IsArrLimit X L μ →
        c₁ ≤ variance (fun ζ : FieldArray => ζ unitPair (0, 0)) (μ : Measure FieldArray) :=
  variance_ge_of_isArrLimit_of_arr ArrLimit.exists_isArrLimit ArrLimit.map_timeShift
  ArrLimit.ae_isComposable ArrLimit.iIndepFun_steps ArrLimit.map_eval_sub_kin ArrLimit.unity
  ArrLimit.pressure m M X h1 h2 h3

end FPPFluctuations.Negative
