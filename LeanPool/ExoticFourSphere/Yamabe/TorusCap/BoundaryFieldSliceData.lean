/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Hexagonal.Basic
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusCharts
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.ThreeTorus

/-!
# Torus Cap: Boundary Field Slice Data
-/

namespace ExoticFourSphere

public section
noncomputable section

namespace Yamabe.TorusCap
open Manifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Plain derivative in the direction of the i-th frame vector `Hexagonal.e i`. -/
@[expose] def sliceDerivative (i : Fin 3) (u : Tor3 → E) (y : Tor3) : E :=
  diff u y (Hexagonal.e i)

end Yamabe.TorusCap

end

end

end ExoticFourSphere
