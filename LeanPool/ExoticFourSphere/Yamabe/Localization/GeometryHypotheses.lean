/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Localization.GeometryPath
public import LeanPool.ExoticFourSphere.Yamabe.PairedFillings.Compatibility

namespace OAI

/-! # The geometric statement fed into Localization -/

set_option autoImplicit false
@[expose] public noncomputable section

open Set Filter

namespace Yamabe.Localization
open Manifolds

/-- Geometric inputs, arbitrarily deep and on shapes whose post-surgery
space is the fixed candidate. -/
def GeometricInput (X : MeasuredManifold.{0} (Rn 4)) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ ν ∈ Ioc (0:ℝ) 1, ∃ coreModel : Holonomy.CoreModel, coreModel.Regular ∧
    ∃ C : ℝ, B ≤ C ∧ ∀ e ∈ Ioc (0:ℝ) 1, ∀ᶠ R in atTop,
      ∃ s : PairedFillings, s.Compatible ∧ s.filling .new = X ∧
        Nonempty (GeometryPath s coreModel B ν C R e)

end Yamabe.Localization

end

end OAI
