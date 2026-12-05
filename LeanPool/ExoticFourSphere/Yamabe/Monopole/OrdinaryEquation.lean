/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Equation
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.GaugeMoment
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinAxes
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Solder.FrameConnection

/-!
# Ordinary monopole equation
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section

namespace Yamabe.Monopole

open Yamabe.Manifolds Set
open scoped Yamabe.NormedInstances

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Equation

/-- Background coefficients for the ordinary monopole equations.
Uses the Levi-Civita spin connection, computed within a set. -/
def ordinaryW (P : Bundle X SO4) (θ : Solder X E4) (s : Set X) : Equation X where
  solderForm := θ
  rotationConnection := θ.leviCivitaWithin P s
  prescription := fun _ => Spinor.moment

/-- Abbreviation for `ordinaryW P θ univ`. -/
abbrev ordinary (P : Bundle X SO4) (θ : Solder X E4) := ordinaryW P θ univ

end Equation

end Yamabe.Monopole

end

end

end ExoticFourSphere
