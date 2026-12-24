/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Pack.Wedge
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! The descending one-step kernel of MQR, translated by its mean. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The filter on the positive subtype induced by approaching zero from the right. -/
def positiveAtZero : Filter TASEP.Positive := comap Subtype.val (𝓝[>] (0 : ℝ))

/-- The geometric distribution with mass `2 ^ (-(j + 1))` at `j`. -/
noncomputable def geometricStep : Measure ℕ :=
  Measure.sum fun j : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) • Measure.dirac j

/-- Center a geometric increment by subtracting it from one. -/
def centeredStep (j : ℕ) : ℝ := 1 - (j : ℝ)

instance geometricStep_prob : IsProbabilityMeasure geometricStep where
  measure_univ := by
    have h : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) 1 := by
      convert hasSum_geometric_two' 1 using 1
      ext j
      rw [div_pow, one_pow, pow_succ', div_mul_eq_div_div]
    rw [geometricStep, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h.summable, h.tsum_eq,
      ENNReal.ofReal_one]

theorem geometricStep_real_singleton (j : ℕ) :
    geometricStep.real {j} = (1 / 2 : ℝ) ^ (j + 1) := by
  rw [measureReal_def, geometricStep, Measure.sum_smul_dirac_singleton,
    ENNReal.toReal_ofReal (by positivity)]

theorem measurable_centeredStep : Measurable centeredStep :=
  measurable_of_countable _

end KPZDirectedLandscape.KPZFixedPoint
