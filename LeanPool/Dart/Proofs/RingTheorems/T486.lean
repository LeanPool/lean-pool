/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P37.Def
public import LeanPool.Dart.Ring
public import Mathlib.Algebra.GroupWithZero.Idempotent

/-! # Database of Ring Theory logic entry 000486 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000486`: *"ring is strongly connected `<==>` has Idempotents $\{0,1\}$."* -/
@[dart_ring_theorem]
theorem T486 : P37 R ↔ idempotents R = {0, 1} := by
  constructor
  · intro h
    ext x
    simp only [idempotents, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨h x, ?_⟩
    rintro (rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one
  · intro h x hx
    have : x ∈ idempotents R := hx
    rwa [h, Set.mem_insert_iff, Set.mem_singleton_iff] at this

end DartLean
