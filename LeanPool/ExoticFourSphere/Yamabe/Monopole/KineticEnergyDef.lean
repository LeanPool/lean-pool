/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Operator
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Solder.Forms

/-!
# Kinetic energy density

Squared Hilbert–Schmidt norm of spinor covariant derivative, expressed in
solder orthonormal frame.
-/

namespace ExoticFourSphere

@[expose] public noncomputable section

namespace Yamabe.Monopole.Equation
open Manifolds

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]

/-- Kinetic energy density. -/
def kinW (q : Equation X) (B : Bundle X SpinGaugeGroup) (z : Configuration X) (s : Set X)
    (x : X) : ℝ :=
  ∑ i, ‖q.nablaW B z.A z.v s x (q.solderForm.frame x i)‖ ^ 2

/-- Kinetic energy density. -/
abbrev kineticDensity (q : Equation X) (B : Bundle X SpinGaugeGroup) (z : Configuration X) : X →
  ℝ :=
  q.kinW B z Set.univ

theorem kinW_nonneg (q : Equation X) (B : Bundle X SpinGaugeGroup) (z : Configuration X)
    (s : Set X) (x : X) :
    0 ≤ q.kinW B z s x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem kineticDensity_nonneg (q : Equation X) (B : Bundle X SpinGaugeGroup)
    (z : Configuration X) (x : X) :
    0 ≤ q.kineticDensity B z x :=
  kinW_nonneg ..

end Yamabe.Monopole.Equation

end

end ExoticFourSphere
