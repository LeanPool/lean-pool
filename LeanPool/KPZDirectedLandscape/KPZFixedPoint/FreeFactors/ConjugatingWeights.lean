/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FredholmMeasure
public import LeanPool.KPZDirectedLandscape.Fredholm.Thresholds.Measure
import Mathlib.MeasureTheory.Function.L2Space

/-! Ranked polynomial weights on the tagged observation space. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The square root of the integral of a real factor squared. -/
noncomputable def factorL2 {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : ℝ :=
  Real.sqrt (∫ x, f x ^ 2 ∂μ)

/-- The polynomial weight used to conjugate the packed kernel at an observation node. -/
noncomputable def packedConjugatingWeight {m : ℕ} (ξ : Fin m → ℝ) (u : Fin m × ℝ) : ℝ :=
  (1 + u.2 ^ 2) ^ ((Finset.univ.filter fun i => ξ i < ξ u.1).card + 1)

theorem packedConjugatingWeight_one_le {m : ℕ} (ξ : Fin m → ℝ) (u : Fin m × ℝ) :
    1 ≤ packedConjugatingWeight ξ u := by
  unfold packedConjugatingWeight
  exact one_le_pow₀ (by linarith only [sq_nonneg u.2])

theorem packedConjugatingWeight_pos {m : ℕ} (ξ : Fin m → ℝ) (u : Fin m × ℝ) :
    0 < packedConjugatingWeight ξ u :=
  zero_lt_one.trans_le (packedConjugatingWeight_one_le ξ u)

theorem packedConjugatingWeight_measurable {m : ℕ} (ξ : Fin m → ℝ) :
    Measurable (packedConjugatingWeight ξ) := by
  unfold packedConjugatingWeight
  exact (measurable_const.add (measurable_snd.pow_const 2)).pow
    ((Measurable.of_discrete : Measurable
      (fun i : Fin m => (Finset.univ.filter fun j => ξ j < ξ i).card + 1)).comp measurable_fst)

end KPZDirectedLandscape.KPZFixedPoint
