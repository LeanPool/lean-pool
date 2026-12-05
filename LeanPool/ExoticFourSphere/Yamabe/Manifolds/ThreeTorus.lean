/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Manifolds: Three Torus
-/

namespace ExoticFourSphere

@[expose] public section

/-- Abbreviation for `Fin 3 → UnitAddCircle`. -/
abbrev Yamabe.Manifolds.Tor3 := Fin 3 → UnitAddCircle

end

end ExoticFourSphere
