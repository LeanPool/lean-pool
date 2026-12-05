/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Sobolev.Order

namespace OAI

/-!
# Standard gauge Sobolev order

The equation takes values at order `gaugeOrder`. Configurations have one extra
Sobolev derivative, and gauges have two.
-/

public section
namespace Yamabe.Gauge
open Sobolev

def baseOrder : Nat := 16

theorem baseOrder_eq : baseOrder = 16 := (rfl)

instance : HighOrder baseOrder := ⟨Nat.le_refl _⟩

abbrev gaugeOrder := baseOrder + 4

end Yamabe.Gauge

end

end OAI
