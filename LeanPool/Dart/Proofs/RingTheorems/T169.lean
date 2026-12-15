/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P12.Def
public import LeanPool.Dart.Proofs.RingProperties.P14.Def
public import LeanPool.Dart.RingProperties.P40.Def

/-! # Database of Ring Theory logic entry 000169 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000169` (variety 1, equivalence):
"ring is strongly regular ↔ ring is Abelian AND ring is von Neumann regular".

`P12` ("strongly regular") is formalized in this repo as "von Neumann regular (`P14`) and
reduced", so the two directions each carry real content:

* Forward: a reduced ring has all its idempotents central
  (`IsIdempotentElem.mul_comm_of_isReduced`), giving `P40`; `P14` is immediate.
* Backward: `P40 ∧ P14 → IsReduced` is `isReduced_of_abelian_of_vonNeumannRegular`.

Both lemmas live in `DartLean/Slop/Regular/VonNeumannRegular.lean`. -/
@[dart_ring_theorem]
theorem T169 : P12 R ↔ P40 R ∧ P14 R := by
  dsimp [P12, P14, P40]
  constructor
  · rintro ⟨hreg, hred⟩
    refine ⟨fun e he x ↦ ?_, hreg⟩
    exact IsIdempotentElem.mul_comm_of_isReduced he x
  · rintro ⟨habel, hreg⟩
    exact ⟨hreg, isReduced_of_abelian_of_vonNeumannRegular habel hreg⟩

end DartLean
