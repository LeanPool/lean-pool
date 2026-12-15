/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P84.Def

/-! # Database of Ring Theory logic entry 000001 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000001`: "ring is commutative ===> ring is duo on the left and right".

`P1` (commutative) is a `SymmetricRingProperty`; `P84` ("duo") is a plain `RingProperty`, so
following this repo's left-handed convention we state the conclusion as `P84.left R`, i.e. every
left ideal of `R` is two-sided. DART's "on the left and right" is covered because the statement is
generic in `R`: instantiating at `R := Sᵐᵒᵖ` (which is commutative whenever `S` is) yields
`P84.right S` for free.

The proof is immediate: for `a ∈ I` and `b : R`, `a * b = b * a = b • a ∈ I` by
    `Submodule.smul_mem`. -/
@[dart_ring_theorem]
theorem T1 : P1 R → P84.left R ∧ P84.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P1, P84]
  intro h I
  exact ⟨fun b ha ↦ mul_comm' b _ ▸ I.smul_mem b ha⟩

end DartLean
