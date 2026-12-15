/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Elliptic.FirstOrderDef
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.SobolevSpace

/-!
The Sobolev realization of a first-order differential operator lowers the regularity order by
one.
-/

namespace ExoticFourSphere

public section
noncomputable section


namespace Yamabe.Elliptic

open Manifolds
open scoped NormedInstances

variable {X : Type} [TopologicalSpace X] [Space X]
variable {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Sobolev realization on a compact manifold. -/
def sobolevOperator (m : ℕ) (P : VectorBundle X V) (Q : VectorBundle X W) (D : (X → V) → X → W) :
    P.SobolevSections (m + 1) →L[ℝ] Q.SobolevSections m :=
  fderiv ℝ (fun u : P.SobolevSections (m + 1) => Q.toSobolev m (D u.val)) 0

theorem sobolevOperator_def (m : ℕ) (P : VectorBundle X V) (Q : VectorBundle X W)
    (D : (X → V) → X → W) :
    sobolevOperator m P Q D = fderiv ℝ (fun u : P.SobolevSections (m + 1) =>
      Q.toSobolev m (D u.val)) 0 := by rfl

end Yamabe.Elliptic

end

end

end ExoticFourSphere
