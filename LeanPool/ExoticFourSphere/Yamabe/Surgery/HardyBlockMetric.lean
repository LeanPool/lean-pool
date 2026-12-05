/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.BlockPoint.PantsProducts
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.Pants.CollarData
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.Pants.GeometryData

/-!
# Crude pointwise metric bound on blocks
-/

namespace ExoticFourSphere

@[expose] public section
namespace Yamabe.Surgery

open Manifolds

/-- Cost to move along one pants factor. Only an upper bound, and
no improvement over inverse cuff depth even along angular directions. -/
structure HardyPoint (C : ℝ) (x : BlockPoint) (g : Gram ((ℝ × ℝ) × (ℝ × ℝ))) : Prop where
  fst (v : ℝ × ℝ) :
    x.coordinates.1.boundary ^ 2 * g (v,0) (v,0) ≤ C * Pants.metric x.coordinates.1 v v
  snd (v : ℝ × ℝ) :
    x.coordinates.2.boundary ^ 2 * g (0,v) (0,v) ≤ C * Pants.metric x.coordinates.2 v v

end Yamabe.Surgery

end

end ExoticFourSphere
