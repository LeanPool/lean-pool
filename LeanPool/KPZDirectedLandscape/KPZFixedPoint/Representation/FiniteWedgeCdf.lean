/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Representation.PackedFrame
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Recenter.Rightmost
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Representation.ProbabilityOrder
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Representation.Marginals
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.PackedLimit.OneSidedLimit

/-! The packed probability limit and its finite-wedge CDF comparisons. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- Joint CDF convergence for far-left finite-particle truncations of packed finite-wedge
TASEP, at fixed positive time and strictly increasing spatial observation points.
The source for the one-sided formula is Proposition 3.6 in the Acta Mathematica edition of
Matetski–Quastel–Remenik. Their Theorem 3.8 gives the general UC convergence result. -/
theorem tendsto_packedCdf_mqrCdf {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    Tendsto (fun ε : TASEP.Positive =>
      TASEP.packedCdf (packedWedge h) ε r (fun i => ξ i - h.sites.max' h.nonempty) b)
      positiveAtZero (𝓝 (mqrCdf h r ξ hξ b)) :=
  tendsto_packedCdf_mqrCdf_of_inputs TASEP.packed_one_sided_limit h r ξ hξ b

theorem mqrCdf_mem_Icc {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    mqrCdf h r ξ hξ b ∈ Icc 0 1 :=
  mqrCdf_mem_Icc_of_inputs TASEP.packed_one_sided_limit h r ξ hξ b

theorem monotone_mqrCdf_thresholds {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) :
    Monotone (mqrCdf h r ξ hξ) :=
  monotone_mqrCdf_thresholds_of_inputs TASEP.packed_one_sided_limit h r ξ hξ

theorem mqrCdf_le_onePoint {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) (i : Fin m) :
    mqrCdf h r ξ hξ b ≤ mqrCdfOne h r (ξ i) (b i) :=
  mqrCdf_le_onePoint_of_inputs TASEP.packed_one_sided_limit h r ξ hξ b i

theorem one_sub_mqrCdf_le_sum {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    1 - mqrCdf h r ξ hξ b ≤ ∑ i, (1 - mqrCdfOne h r (ξ i) (b i)) :=
  one_sub_mqrCdf_le_sum_of_inputs TASEP.packed_one_sided_limit h r ξ hξ b

end KPZDirectedLandscape.KPZFixedPoint
