/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.VectorBundle

/-!
# Bundle: Fiber Maps
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Yamabe.Manifolds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Bundle

variable {X : Type*}

/-- A fiberwise function written in frames around x. -/
def inFrames (P : VectorBundle X E) (Q : VectorBundle X F) (x : X) (f : X → E → F) (p : X × E)
  : F :=
  (Q.frame x p.1).symm (f p.1 (P.frame x p.1 p.2))

variable [TopologicalSpace X] [Space X]

/-- Regularity of a nonlinear map of vector bundles at x (within s). Uses frames
on the base. Requires regularity over the entire fiber, including at all nearby
base points. For germwise regularity at a particular fiber point one can use
`SmoothWithin` directly on `nf`. -/
def SmoothFiberMapWithin (P : VectorBundle X E) (Q : VectorBundle X F) (n : ℕ∞) (f : X → E → F)
    (s : Set X) (x : X) : Prop :=
  ∀ᶠ y in 𝓝[insert x s] x, ∀ v, SmoothWithin n (P.inFrames Q x f) (Prod.fst ⁻¹' insert x s) (y,v)

/-- Smooth fiber map at defined by `P.SmoothFiberMapWithin Q n f univ x`. -/
def SmoothFiberMapAt (P : VectorBundle X E) (Q : VectorBundle X F) (n : ℕ∞) (f : X → E → F)
    (x : X) : Prop :=
  P.SmoothFiberMapWithin Q n f univ x

/-- The condition `∀ x ∈ s, P.SmoothFiberMapWithin Q n f s x`. -/
def SmoothFiberMapOn (P : VectorBundle X E) (Q : VectorBundle X F) (n : ℕ∞) (f : X → E → F)
    (s : Set X) : Prop :=
  ∀ x ∈ s, P.SmoothFiberMapWithin Q n f s x

/-- The smooth fiber map condition `∀ x, P.SmoothFiberMapAt Q n f x`. -/
def SmoothFiberMap (P : VectorBundle X E) (Q : VectorBundle X F) (n : ℕ∞) (f : X → E → F) : Prop :=
  ∀ x, P.SmoothFiberMapAt Q n f x

attribute [jet_goal f 2] SmoothFiberMapWithin
attribute [jet_abbrev] SmoothFiberMapAt SmoothFiberMapOn SmoothFiberMap

end Bundle
end Yamabe.Manifolds

end

end

end ExoticFourSphere
