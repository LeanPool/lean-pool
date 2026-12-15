/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Localization.EquationConstructionDef
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinControl

/-! Uniform equation bounds from geometry constants. -/

namespace ExoticFourSphere

@[expose] public noncomputable section

open Set Filter Topology

namespace Yamabe.Localization

open Manifolds Monopole
open scoped Yamabe.NormedInstances

namespace HybridGeometry

/-- The constant controls the stated uniform estimates under the two lower bounds. -/
def IsControl (B C K : ℝ) : Prop :=
  1 ≤ K ∧ ∀ (_ : 1 ≤ B) (_ : 1 ≤ C)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : MeasuredManifold.{0, 0} E) (b : HybridGeometry X) (o : Orientation X) (P
      : Bundle X SO4) (q : Equation X) (t : ℝ),
    P.Regular ⊤ → b.Regular o → b.Bound B C → b.AssociatedEquation o P q B t →
    ∀ x, q.ControlAt P K x ∧ q.Growth K x

/-- Chosen constant in maximum-principle equation estimates. -/
@[irreducible]
def controlConstant (B C : ℝ) : ℝ := Classical.epsilon (IsControl B C)

end HybridGeometry
end Yamabe.Localization

end

end ExoticFourSphere
