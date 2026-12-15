/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.RingProperties.P37.Def

import TauCeti.RingTheory.LocalRing.Basic

/-! # Database of Ring Theory logic entry 000098 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000098`: a local ring is "strongly connected", i.e. its only idempotents are `0` and `1`
(`P23 ⟹ P37`).

Mathlib has `Ideal.isIdempotentElem_iff_eq_bot_or_top_of_isLocalRing`
(idempotent *ideals* of a Noetherian commutative local ring), but nothing about idempotent
*elements* of a general local ring; TauCeti supplies that noncommutative case directly
(`IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing`).

This holds for an arbitrary, possibly noncommutative, local
ring. -/
@[dart_ring_theorem]
theorem T98 : P23 R → P37 R := by
  dsimp [P23, P37]
  intro h e he
  have _ : IsLocalRing R := h
  exact IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing he

end DartLean
