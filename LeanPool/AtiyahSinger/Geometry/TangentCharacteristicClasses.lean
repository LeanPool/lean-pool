/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.TangentMetric
public import LeanPool.AtiyahSinger.Topology.BundleCompactSupportCharacter

/-!
# Characteristic components on the original tangent bundle

Public module ID: M1469.

T02. A supplied smooth tangent metric installs mathlib's native
RiemannianBundle instances, whose fiber topology is definitionally the
original topology. The existing bundle compact-support Chern character
therefore acts on the unchanged tangent total space and original K class.
Its one-point comparison retains that same class, singleton infinity and
original reduced character.

Sources: SG III.11, Proposition 11.14, and III.13, the first Theorem 13.8,
equation (13.18), pp.254–255.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle CategoryTheory ComplexBundle
open scoped Bundle Manifold ContDiff TensorProduct


attribute [local instance] t2Space_fiberBundleTotal locallyCompactSpace_fiberBundleTotal

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "TM" => TangentBundle 𝓘(ℝ, V) M
local notation "T" => (TangentSpace 𝓘(ℝ, V) : M → Type)

namespace SmoothTangentMetric

/-- The original supported character on TM, with the supplied metric's native fiber instances. -/
def tangentCompactSupportChernCharacterComponent
    (g : SmoothTangentMetric (n := n) (M := M)) (k : ℕ) :
    CompactSupportKZero TM →+ compactSupportCohomology ℚ TM (2 * k) := by
  -- The native mechanism retains the original fiber topology and vector operations.
  letI : RiemannianBundle T := ⟨g.toRiemannianMetric⟩
  -- State the continuity certificate explicitly for these same induced inner products.
  letI : IsContinuousRiemannianBundle V T :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  exact bundleCompactSupportChernCharacterComponent n T k

/-- The tangent character maps to the reduced character of exactly its original supported class. -/
theorem tangentCompactSupportChernCharacterComponent_toOnePoint
    (g : SmoothTangentMetric (n := n) (M := M)) (k : ℕ) (a : CompactSupportKZero TM) :
    compactSupportCohomologyToOnePoint ℚ TM (2 * k)
        (g.tangentCompactSupportChernCharacterComponent k a) =
      reducedChernCharacterComponent (OnePoint.infty : OnePoint TM) k a := by
  /- Stage 1: install the same native RiemannianBundle certificate from
  g.toRiemannianMetric as in the character definition. This preserves
  the original tangent topology and all vector operations.
  Stage 2: apply bundleCompactSupportChernCharacterComponent_toOnePoint
  at n, the unchanged tangent family T, k and the original class a.
  It cancels the inverse of the specified one-point comparison, giving
  exactly the displayed reduced character, without replacing the symbol. -/
  let : RiemannianBundle T := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle V T :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  exact bundleCompactSupportChernCharacterComponent_toOnePoint n T k a

end SmoothTangentMetric

end AtiyahSinger
