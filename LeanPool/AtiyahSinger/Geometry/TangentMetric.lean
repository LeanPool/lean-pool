/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.SmoothRiemannianMetric
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! # Smooth metrics on the original tangent bundle -/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]

/-- A smooth positive definite metric on the original tangent fibers and their topology. -/
abbrev SmoothTangentMetric : Type _ :=
  ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
    (EuclideanSpace ℝ (Fin n))
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) : M → Type _)

/-- A second-countable Hausdorff smooth manifold admits a smooth tangent metric. -/
theorem SmoothTangentMetric.nonempty [T2Space M] [SecondCountableTopology M] :
    Nonempty (SmoothTangentMetric (n := n) (M := M)) := by
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  exact nonempty_contMDiffRiemannianMetric (EuclideanSpace ℝ (Fin n))
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) : M → Type _)

end AtiyahSinger
