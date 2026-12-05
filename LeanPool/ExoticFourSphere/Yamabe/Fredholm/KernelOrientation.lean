/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Fredholm.Orientation
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Convergence of oriented finite-dimensional subspaces
-/

namespace ExoticFourSphere

@[expose] public section

namespace Yamabe.Fredholm

open Filter
open scoped Topology

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convergent family of trivializations for subspaces `Ks x`, with limit `K`. -/
structure SubspaceFrame (l : Filter X) (Ks : X → Submodule ℝ E) (K : Submodule ℝ E) where
  finite_dimensional : FiniteDimensional ℝ K
  /-- Map in the form `∀ x, K →ₗ[ℝ] Ks x`. -/
  map : ∀ x, K →ₗ[ℝ] Ks x
  bijective : ∀ᶠ x in l, Function.Bijective (map x)
  converges : ∀ v : K, Tendsto (fun x => (map x v : E)) l (𝓝 (v : E))

/-- Convergence of finite-dimensional oriented subspaces. -/
def SubspaceLimit (l : Filter X) (Ks : X → Submodule ℝ E) (os : ∀ x, LinearOrientation (Ks x))
    (K : Submodule ℝ E) (o : LinearOrientation K) : Prop :=
  ∃ c : SubspaceFrame l Ks K, ∀ᶠ x in l, LinearOrientation.fmap (c.map x) o = os x

end Yamabe.Fredholm

end

end ExoticFourSphere
