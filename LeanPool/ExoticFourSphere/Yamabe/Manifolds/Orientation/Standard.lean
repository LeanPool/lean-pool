/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Fredholm.ManifoldOrientation
public import LeanPool.ExoticFourSphere.Yamabe.Rn.Coordinates

/-! The standard orientation on `Rn n`. -/

namespace ExoticFourSphere

@[expose] public section
noncomputable section
open Yamabe.Fredholm

namespace Yamabe

/-- The standard orientation on `Rn n`. -/
def Fredholm.LinearOrientation.coordinateOrientation (n : ℕ) : LinearOrientation (Rn n) :=
  LinearOrientation.cmap (Rn.equiv n).symm.toContinuousLinearMap (LinearOrientation.standard n)

lemma Fredholm.LinearOrientation.pos_rn (n : ℕ) : LinearOrientation.Pos
    (LinearOrientation.standard n) (LinearOrientation.coordinateOrientation n)
    (Rn.equiv n).symm.toContinuousLinearMap :=
  ⟨(Rn.equiv n).symm.bijective, rfl⟩

namespace Manifolds

/-- The standard orientation on `Rn n`. -/
def Orientation.rn (n : ℕ) : Orientation (Rn n) :=
  Orientation.const (LinearOrientation.coordinateOrientation n)

end Manifolds
end Yamabe

end

end

end ExoticFourSphere
