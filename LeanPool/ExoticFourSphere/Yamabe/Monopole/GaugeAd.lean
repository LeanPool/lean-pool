/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.GaugeLie
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Lie.Adjoint

/-!
# Monopole: Gauge Ad
-/

namespace ExoticFourSphere

@[expose] public section

noncomputable section

namespace Yamabe.Monopole

open Manifolds

/-- The smooth adjoint action on the gauge Lie algebra. -/
abbrev CoveringGaugeGroup.ad : CoveringGaugeGroup →G (GaugeAlgebra ≃L[ℝ] GaugeAlgebra) :=
    Lie.Ad CoveringGaugeGroup

/-- Lie bracket on the gauge algebra. -/
abbrev GaugeAlgebra.bracket : GaugeAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra :=
    Lie.ad CoveringGaugeGroup

end Yamabe.Monopole

end

end

end ExoticFourSphere
