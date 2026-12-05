/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Riemannian.Metric
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Orientation.Standard

/-! The orientation induced by a solder field. -/

namespace ExoticFourSphere

@[expose] public section

noncomputable section
namespace Yamabe.Manifolds
open Yamabe.Fredholm

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- A solder field induces an orientation by pulling back
the standard orientation. -/
def Solder.orient (θ : Solder X (Rn d)) : Orientation X :=
  Orientation.ofCLM (LinearOrientation.coordinateOrientation d) θ

end Yamabe.Manifolds

end

end

end ExoticFourSphere
