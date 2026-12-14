/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Schanuel.TensorHeight.Obstruction
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Schanuel.Cube.Basic
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Schanuel.TensorHeight.Plane
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Schanuel.TensorHeight.Amplification

/-!
# Existence of a profile with a height obstruction

For each number field in ℂ containing i, we construct a tight conic
profile satisfying the height condition used in the Schanuel proof.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

theorem HeightObstruction.of_estimates :
    TensorPrice.Laws → Cube.Amplification → HeightObstruction := by
  intro laws cube K _ _
  obtain ⟨H, metric, square, v, tight, conic, eq⟩ := cube K K.subtype
  exact ⟨v, tight, conic, height_of_fence K H v eq (fence_plane H
    (fun f => fence_square laws H metric square f))⟩

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
