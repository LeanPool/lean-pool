/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.TraceInterface

/-!
# Localization: Cylinder Trace Test
-/

namespace ExoticFourSphere


@[expose] public section
noncomputable section

namespace Yamabe.Localization.Seam

open Monopole TorusCap

/-- Seam condition for localization estimates. Arguments:
* `tx = true`: transmission; `tx = false`: solo (dummy cap).
* `φ` cap reference, `θ` exterior reference.
* `h` transmission parameter (ignored when solo).
* `u` exterior, `v` cap trace (absolute, not centered). -/
def TraceTest (tx : Bool) (φ θ : TorusAngles) (h : ℝ) (u v : TangentialTrace) : Prop :=
  if tx then θ = φ ∧ Transmission φ h u v else Supported θ u ∧ v = referenceTrace φ

end Yamabe.Localization.Seam

end

end

end ExoticFourSphere
