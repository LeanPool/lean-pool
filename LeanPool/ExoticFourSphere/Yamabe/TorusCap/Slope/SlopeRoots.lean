/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Slope.SlopeFacts
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Chambers.LabelRoots

/-!
# Slope: Slope Roots
-/

namespace ExoticFourSphere

namespace Yamabe.TorusCap.Slope
open Yamabe.Monopole Yamabe.TorusCap.Chambers

public theorem root_labels {p : Slope} {t : TorusAngles} (ht : t ∈ p.labels) :
    DiagonalTorus.gauge t.diag ^ p.nat = GaugeGroup.z := by
  cases p with
  | old => exact root_labels₂ ht
  | new => exact root_labels₃ ht

end Yamabe.TorusCap.Slope

end ExoticFourSphere
