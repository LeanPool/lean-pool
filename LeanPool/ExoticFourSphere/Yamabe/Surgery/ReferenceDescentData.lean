/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.NormedInstances.Basic
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.BlockAssembly
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.CalibrationFamilies

namespace OAI

/-! # Geometry descends -/

set_option autoImplicit false

@[expose] public section
namespace Yamabe.Surgery

open Manifolds Filter Topology
open scoped Yamabe.NormedInstances

/-- Geometry on `blockManifold` whose pullback agrees with the raw signed block data,
up to sign, on a neighbourhood of the closed blocks. -/
def Descends
    (w : ℝ → BlockPoint → SignedCalibration (TangentFiber BlockPoint))
    (v : ℝ → blockManifold → CalibrationClass (TangentFiber blockManifold)) : Prop :=
  ∀ x ∈ BlockPoint.core, ∀ᶠ y in 𝓝 x, ∀ D,
    CalibrationClass.pullFamily blockMap v D y = (w D y).forgetSign

end Yamabe.Surgery

end

end OAI
