/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Sobolev.Order

/-!
# Standard gauge Sobolev order

The equation takes values at order `gaugeOrder`. Configurations have one extra
Sobolev derivative, and gauges have two.
-/

namespace ExoticFourSphere

public section
namespace Yamabe.Gauge
open Sobolev

/-- Base order defined by `16`. -/
def baseOrder : Nat := 16

theorem baseOrder_eq : baseOrder = 16 := (rfl)

instance : HighOrder baseOrder := ⟨Nat.le_refl _⟩

/-- Abbreviation for `baseOrder + 4`. -/
abbrev gaugeOrder := baseOrder + 4

end Yamabe.Gauge

end

end ExoticFourSphere
