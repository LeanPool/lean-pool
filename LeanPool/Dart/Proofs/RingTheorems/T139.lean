/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P93.Def
public import LeanPool.Dart.Proofs.RingProperties.P15.Def

/-! # Database of Ring Theory logic entry 000139 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000139`: "ring is free ideal ring on the left or right ===> ring is semi free
ideal ring".

`P93` (fir) is a plain `RingProperty`, so the hypothesis is `P93.left R` per this repo's
left-handed convention: *every* left ideal is free, plus `InvariantBasisNumber R`. `P15` (semifir)
is a `SymmetricRingProperty` asking only that every *finitely generated* ideal is free, plus the
same IBN clause (`P44 R`). So the implication is a straight weakening: forget the
finite-generation hypothesis and reuse freeness, and pass IBN through unchanged.

DART states the hypothesis as "on the left or right"; a right fir gives the same conclusion by
instantiating this theorem at `Rᵐᵒᵖ` and using that `P15` is symmetric — no separate proof needed.
-/
@[dart_ring_theorem]
theorem T139 : P93.left R ∨ P93.right R → P15 R := by
  refine SymmetricRingProperty.of_left_or_right_imp (fun R _ ↦ ?_)
  dsimp [P93, P15, RingProperty.left, P44]
  intro h
  exact ⟨fun I _ ↦ h.1 I, h.2⟩

end DartLean
