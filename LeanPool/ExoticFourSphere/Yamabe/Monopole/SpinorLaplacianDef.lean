/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.LaplacianOperators
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Equation
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.ConfigurationFiber

/-!
# Monopole: Spinor Laplacian Def
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section
open Yamabe.Manifolds
open Filter
open scoped Yamabe.NormedInstances RealInnerProductSpace Topology

namespace Yamabe.Monopole.Equation

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (q : Equation X)

/-- Scalar Laplacian of squared spinor norm. -/
abbrev heat (z : Configuration X) := laplacian q.metric (fun x => ‖z.v x‖^2)

end Yamabe.Monopole.Equation

end

end

end ExoticFourSphere
