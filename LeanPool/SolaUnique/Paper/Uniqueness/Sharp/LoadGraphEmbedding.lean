/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-! # Sharp: Load Graph Embedding -/

public section

open MeasureTheory

namespace PLaplace.Paper.lem_sharp

/-- `lem:sharp#load-graph-embedding`.
The value-gradient map is a linear isometry for the Sobolev graph norm, and every load induces
a continuous linear functional on its range. -/
theorem load_graph_embedding {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) [Fact (1 ≤ p)] :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    let P := ENNReal.ofReal p
    ∃ D : SobolevSpace Ω p →ₗᵢ[ℝ]
        WithLp P (Lp ℝ P μ × Lp (EuclideanSpace ℝ (Fin n)) P μ),
      (∀ w, D w = WithLp.toLp P (w.value, w.grad)) ∧
      ∀ L : StrongDual ℝ (SobolevSpace Ω p),
        ∃ F : StrongDual ℝ (LinearMap.range D.toLinearMap),
          ∀ w, F (D.equivRange w) = L w := by
  intro μ P
  let D := (sobolevSubmodule Ω p).subtypeₗᵢ
  refine ⟨D, fun _ => rfl, fun L => ⟨L.comp
      D.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap, ?_⟩⟩
  intro w
  exact congrArg L (D.equivRange.symm_apply_apply w)

end PLaplace.Paper.lem_sharp

end
