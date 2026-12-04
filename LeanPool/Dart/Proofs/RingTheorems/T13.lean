/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.Proofs.RingProperties.P88.Def

/-! # Database of Ring Theory logic entry 000013 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000013`: Noetherian ⟹ ACC on principal ideals.

DART states this on the right; following this repo's convention we formalize the left-handed
reading (`P64.left`/`P88.left`, i.e. Mathlib's `IsNoetherianRing R = IsNoetherian R R` on left
ideals). The `.right` instance for any concrete ring falls out by instantiating at `Rᵐᵒᵖ`.

With `P88` phrased as `WellFoundedGT` on the *subtype* of
principal ideals, the statement is a direct consequence of `IsNoetherian.wellFoundedGT` (ACC on
all left ideals) plus `Subtype.wellFoundedGT` (a subtype of a well-founded-`>` order is
well-founded-`>`), with no commutativity or domain hypothesis. -/
@[dart_ring_theorem]
theorem T13 : P64.left R → P88.left R := by
  dsimp [P64, P88]
  intro h
  have : WellFoundedGT (Ideal R) := h.wellFoundedGT
  infer_instance

end DartLean
