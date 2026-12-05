/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Equation
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.GaugeMoment

/-!
# Monopole: Quartic Bounds Def
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section
open Yamabe.Manifolds
open scoped Yamabe.NormedInstances RealInnerProductSpace Topology

namespace Yamabe.Monopole.Equation

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (q : Equation X)

/-- Coercive quartic lower bound on the curvature pairing,
parameterized by `C ≥ 1`. -/
def Coercive (C : ℝ) (x : X) : Prop :=
  ∀ v : Spinor, ‖v‖ ^ 4 ≤ C * ⟪q.prescription x v, Spinor.moment v⟫ + C ^ 2

/-- At-most quadratic growth of the curvature prescription. -/
def Growth (C : ℝ) (x : X) : Prop :=
  ∀ v : Spinor, ‖q.prescription x v‖ ≤ C * (1 + ‖v‖ ^ 2)

end Yamabe.Monopole.Equation

end

end

end ExoticFourSphere
