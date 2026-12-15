/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Elliptic.SobolevOperatorDef
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.SobolevSpace

/-!
# Elliptic: Sobolev Laplacian
-/

namespace ExoticFourSphere

public section

namespace Yamabe.Elliptic

open Yamabe.Manifolds

variable {X V W : Type} [TopologicalSpace X] [Space X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `D'D+t` on Sobolev spaces. -/
@[expose] noncomputable def sobolevLaplacian (m : ℕ) (P : VectorBundle X V) (Q : VectorBundle X W)
    (D : (X → V) → X → W) (D' : (X → W) → X → V) (t : ℝ) :
    P.SobolevSections (m + 2) →L[ℝ] P.SobolevSections m :=
  (sobolevOperator m Q P D').comp (sobolevOperator (m + 1) P Q D) + t • P.lower (m + 2) m

end Yamabe.Elliptic

end

end ExoticFourSphere
