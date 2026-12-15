/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Sobolev.Modes

/-!
# Boundary: Trace Def
-/

namespace ExoticFourSphere

@[expose] public section

namespace Yamabe.Boundary

/-- Trace Sobolev space on the boundary three-torus in Hartley coordinates.
`Trace m E` is order `m - 1/2`, a match to traces of order-`m` bulk fields. -/
abbrev Trace (m : ℕ) (E : Type*) [NormedAddCommGroup E] :=
  Sobolev.Modes (Fin 3) E ((m : ℝ) - 1/2)

end Yamabe.Boundary

end

end ExoticFourSphere
