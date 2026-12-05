/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Boundary

/-! Local half-space chart condition. -/

namespace ExoticFourSphere

@[expose] public section

namespace Yamabe.Manifolds

open Set

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞}

/-- HasBoundaryCharts-space chart at `x`. -/
def BoundaryChartAt (n : ℕ∞) (x : X) : Prop :=
  ∃ (f : X → TangentFiber X) (g : E → X) (L : E →L[ℝ] ℝ), LocalInverseWithin n f g univ {z | 0
    ≤ L z} x

lemma HasBoundaryCharts.halfAt (n : ℕ∞) [h : HasBoundaryCharts X n] (x : X) :
    BoundaryChartAt n x := h.chart _

lemma half_iff : HasBoundaryCharts X n ↔ ∀ x : X, BoundaryChartAt n x :=
  ⟨fun _ => HasBoundaryCharts.halfAt n, fun h => ⟨h⟩⟩

end Yamabe.Manifolds

end

end ExoticFourSphere
