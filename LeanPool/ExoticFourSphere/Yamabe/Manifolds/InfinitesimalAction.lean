/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.NormedInstances.Basic
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Pullback
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinorAct

/-! # Infinitesimal gauge action -/

namespace ExoticFourSphere

@[expose] public section
open scoped Yamabe.NormedInstances
noncomputable section

namespace Yamabe
open Monopole Manifolds

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Tangent action by a gauge Lie algebra element. Sign for *left* gauge action. -/
def Manifolds.Bundle.actionDerivativeWithin (B : Bundle X SpinGaugeGroup) (ξ : X → GaugeAlgebra)
    (z : Configuration X) (s : Set X) : Configuration X :=
  Configuration.pair
    (-B.gaugeAlgebraBundle.covariantDerivativeWithin (Connection.ad AdjointGaugeGroup z.A) ξ s)
    (fun x => Spinor.act (ξ x) (z.v x))

/-- Abbreviation for `B.actionDerivativeWithin ξ z Set.univ`. -/
abbrev Manifolds.Bundle.actionDerivative (B : Bundle X SpinGaugeGroup) (ξ : X → GaugeAlgebra)
    (z : Configuration X) : Configuration X :=
  B.actionDerivativeWithin ξ z Set.univ

end Yamabe

end

end

end ExoticFourSphere
