/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.BundleLinearEquivTopology
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Space.Smoothness

/-!
# Manifolds: Bundle Linear Equiv Charts
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Yamabe.Manifolds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

instance : Space (E ≃L[ℝ] F) :=
  Space.induced clePair continuous_clePair

instance : Unparameterized (E ≃L[ℝ] F) := ⟨fun _ _ => rfl⟩

end Yamabe.Manifolds

end

end

end ExoticFourSphere
