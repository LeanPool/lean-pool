/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Injectivity.PCI
public import LeanPool.Dart.Proofs.RingProperties.P87.Def
public import LeanPool.Dart.Proofs.RingProperties.P147.Def

/-! # Database of Ring Theory logic entry 000594 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000594`: *"ring is PCI ring on the right AND ring is PCI ring on the left `===>`
ring is coherent on the left."*

**Sides (mixed — as in the YAML).**  `PROP_000147` appears with side `3` ("on the right") and with
side `2` ("on the left"), and `PROP_000087` (coherent) with side `2`.  Both `P147` and `P87` are
plain `RingProperty`s (`symmetric = false` in DART for both), and `.right := toPred Rᵐᵒᵖ`
mechanically, so DART's side `3` is this repo's `.right` and side `2` is `.left` directly.

**Status.**  The right-PCI conjunct of the hypothesis is not used: a left PCI ring
is left Noetherian (Damiano Theorem 1, `DartLean.Damiano.thm1`) and a left Noetherian ring is left
coherent (`isLeftCoherentRing_of_isNoetherianRing` = `LOG_000011` = `T11`).  So as an implication
this rule is subsumed by `LOG_000382` + `LOG_000011`. -/
theorem T594_mirror : P147.left R ∧ P147.right R → P87.right R := fun ⟨_, hl⟩ =>
  isLeftCoherentRing_of_isNoetherianRing (Damiano.isNoetherianRing_of_isLeftPCIRing hl)

@[dart_ring_theorem]
theorem T594 : P147.right R ∧ P147.left R → P87.left R := fun ⟨hr, hl⟩ =>
  (RingProperty.left_iff_right_op R).mpr
    (T594_mirror (R := Rᵐᵒᵖ) ⟨hr, (RingProperty.left_iff_right_op R).mp hl⟩)

end DartLean
