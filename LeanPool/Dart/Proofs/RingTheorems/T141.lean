/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P15.Def
public import LeanPool.Dart.RingProperties.P71.Def

/-! # Database of Ring Theory logic entry 000141 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000141`: "ring is semi free ideal ring ===> ring is semihereditary on the left and
right".

`P15` (semifir) says every finitely generated ideal is *free* (plus invariant basis number);
`P71` (semihereditary) says every finitely generated ideal is *projective*. Free modules are
projective (`Module.Projective.of_free`), so the implication is immediate — the IBN half of `P15`
is not needed.

Stated for the left-handed reading of `P71` per this repo's convention; the right-handed version
follows by instantiating at `Rᵐᵒᵖ`, using that `P15` is symmetric. -/
@[dart_ring_theorem]
theorem T141 : P15 R → P71.left R ∧ P71.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P15, P71]
  intro h I hI
  have : Module.Free R I := h.1 I hI
  infer_instance

end DartLean
