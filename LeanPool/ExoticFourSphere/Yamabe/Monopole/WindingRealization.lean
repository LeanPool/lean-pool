/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.GaugeCoverSmooth
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.SmoothGroupHom.Winding

/-!
# Monopole: Winding Realization
-/

namespace ExoticFourSphere

namespace Yamabe.Monopole.UniversalGaugeCover

open Manifolds

public theorem wind_realize {a b} (ha : toGaugeGroup a = 1) (hb : toGaugeGroup b = 1) :
    ∃ f : UnitAddCircle × UnitAddCircle → GaugeGroup, Smooth ⊤ f ∧
      wind (fun t => f ((t : ℝ), 0)) = a ∧
      wind (fun t => f (0, (t : ℝ))) = b :=
  cover.wind_pair ha hb

end Yamabe.Monopole.UniversalGaugeCover

end ExoticFourSphere
