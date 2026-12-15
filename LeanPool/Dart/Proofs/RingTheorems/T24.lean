/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P5.Def
public import LeanPool.Dart.Proofs.RingProperties.P75.Def

/-! # Database of Ring Theory logic entry 000024 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000024`: "ring is semisimple ⟹ ring is V ring on the left and right".

`P5` is `IsSemisimpleRing`, `P75` is the (left) V-ring condition "the Jacobson radical of every
module is zero", spelled as `sInf {N : Submodule R M | IsCoatom N} = ⊥` (definitionally
`Module.jacobson R M = ⊥`).

Over a semisimple ring *every* module is semisimple
(`IsSemisimpleRing.isSemisimpleModule`), and a semisimple module has zero Jacobson radical
(`IsSemisimpleModule.jacobson_eq_bot`), so the conclusion is immediate. -/
@[dart_ring_theorem]
theorem T24 : P5 R → P75.left R ∧ P75.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P5, P75]
  intro h M _ _
  have : IsSemisimpleRing R := h
  exact IsSemisimpleModule.jacobson_eq_bot R M

end DartLean
