/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Continuation.EvaluatedProbes

/-!
# Continuation: Finite Forcing
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section

open scoped Yamabe.NormedInstances

namespace Yamabe.Continuation.PerturbedEquations
open Manifolds Monopole ResolventProbe

variable {X : Type} [TopologicalSpace X] [Space X] [Model X (Rn 4)]
variable {P : Bundle X SO4} {L : Type} [Fintype L]

/-- The monopole operator perturbed by finitely many probe sources. -/
def perturb (g : L → Source P) (q : Equation X) (w : L → ℝ) (B : Bundle X SpinGaugeGroup)
    (c : Configuration X) :
    Output X :=
  q.operator B c + ∑ i, w i • (g i).eval q B c

end Yamabe.Continuation.PerturbedEquations

end

end

end ExoticFourSphere
