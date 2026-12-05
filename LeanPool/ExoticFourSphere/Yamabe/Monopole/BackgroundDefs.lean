/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Equation
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.PrescriptionPullbackDef
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Configurations
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinAxes

/-!
# Validity of a monopole equation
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

/-- The background defines good coefficients on `P` within a set.
Validity of `P` itself is assumed separately when needed. -/
structure RegularBackgroundOn (P : Bundle X SO4) (q : Equation X) (s : Set X) : Prop where
  solder : P.SmoothSolderOn ⊤ q.solderForm s
  alpha : P.SmoothConnectionOn ⊤ q.rotationConnection s
  prescription : Prescription.SmoothEquivariantOn P SpinGaugeGroup.pos SpinGaugeGroup.selfDual
    q.prescription s

/-- Abbreviation for `RegularBackgroundOn P q univ`. -/
abbrev RegularBackground (P : Bundle X SO4) (q : Equation X) := RegularBackgroundOn P q univ

end Equation

end Yamabe.Monopole

end

end

end ExoticFourSphere
