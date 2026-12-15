/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.Proofs.RingProperties.P87.Def

/-! # Database of Ring Theory logic entry 000011 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000011`: "ring is Noetherian on the right ===> ring is coherent on the right".

Both `P64` (Noetherian) and `P87` (coherent) are plain `RingProperty`s, so per this repo's
left-handed convention the rule is formalized as `P64.left R → P87.left R`: `R` left Noetherian
implies every finitely generated *left* ideal is finitely presented as a left `R`-module. DART's
right-handed sentence follows by instantiating at `Rᵐᵒᵖ`.

The proof is the standard one: over a (left) Noetherian ring a finitely generated module is
finitely presented, because the kernel of any presentation is a submodule of a finitely generated
module, hence itself finitely generated. -/
@[dart_ring_theorem]
theorem T11 : P64.left R → P87.left R := by
  dsimp [P64, P87]
  intro h
  have : IsNoetherianRing R := h
  exact (P87_iff R).mp inferInstance

end DartLean
