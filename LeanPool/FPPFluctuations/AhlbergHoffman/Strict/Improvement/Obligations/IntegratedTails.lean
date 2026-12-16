/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.IntegratedTailsAux

/-!
# Integrated tails along paths (Corollary 6.2, `probability:integrated-tails`)

Source: Part V, Corollary 6.2 and Section 6.1. Generic probability on `ℤ²`. Nonnegative fields `U z`
with a partition of `ℤ²` into
`q` classes independent inside each class (the "dependence range uniform in the law index" of the
source), and a
tail bound `P (U z > t) ≤ p t` for `t ≥ T`. For lists of sites with total travel budget `R` (the
list version of
Lemma 6.1; paths are the special case of the support list): `E sup ∑ U z 1{U z > T} ≤ C (R+1) [T
√p(T) + ∫_T^∞ √p]`
(in `[0, ∞]`), and, for `P (U z > t) ≤ A t⁻³` (`t ≥ 1`) and `T ≥ 1`, the bound `C_A (R+1)/√T`.
Proof: layer cake `u 1{u>T} = T 1{u>T} + ∫_T^∞ 1{u>t} dt`, Tonelli, and `sparse_path` at every level
`t ≥ T`
for the events `{t < U z}`.
The hypothesis on `p` is only for levels `t ≥ T` (the only levels used); `p` may take any real
values
(`√` of a negative number is `0`, and then the event has probability `0`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Integrated bound for selected tails (Corollary 6.2). -/
theorem integrated_tails.{v} (q : ℕ+) :
    (∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (U : ℤ × ℤ → Ω → ℝ≥0), (∀ z, Measurable (U z)) →
        ∀ col : ℤ × ℤ → Fin q,
          (∀ r : Fin q, iIndepFun (fun z : {z : ℤ × ℤ // col z = r} => U z) P) →
        ∀ T : ℝ, 0 ≤ T → ∀ p : ℝ → ℝ,
          (∀ z, ∀ t : ℝ, T ≤ t → P {ω | t < (U z ω : ℝ)} ≤ ENNReal.ofReal (p t)) →
          ∀ R : ℕ,
            ∫⁻ ω, ⨆ (l : List (ℤ × ℤ))
                (_ : (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l ((0,
                  0) :: l)).sum ≤ (R : ℤ)),
                ∑ z ∈ l.toFinset, (if T < (U z ω : ℝ) then (U z ω : ℝ≥0∞) else 0) ∂P ≤
              ENNReal.ofReal (C * ((R : ℝ) + 1)) *
                (ENNReal.ofReal (T * Real.sqrt (p T)) +
                  ∫⁻ t in Set.Ioi T, ENNReal.ofReal (Real.sqrt (p t)))) ∧
    (∀ A : ℝ, 0 ≤ A → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (U : ℤ × ℤ → Ω → ℝ≥0), (∀ z, Measurable (U z)) →
        ∀ col : ℤ × ℤ → Fin q,
          (∀ r : Fin q, iIndepFun (fun z : {z : ℤ × ℤ // col z = r} => U z) P) →
          (∀ z, ∀ t : ℝ, 1 ≤ t → P {ω | t < (U z ω : ℝ)} ≤ ENNReal.ofReal (A / t ^ 3)) →
          ∀ T : ℝ, 1 ≤ T → ∀ R : ℕ,
            ∫⁻ ω, ⨆ (l : List (ℤ × ℤ))
                (_ : (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l ((0,
                  0) :: l)).sum ≤ (R : ℤ)),
                ∑ z ∈ l.toFinset, (if T < (U z ω : ℝ) then (U z ω : ℝ≥0∞) else 0) ∂P ≤
              ENNReal.ofReal (C * ((R : ℝ) + 1) / Real.sqrt T)) := by
  exact IntegratedTailsAux.integrated_tails_aux q

end AhlbergHoffman.Strict.Improvement
