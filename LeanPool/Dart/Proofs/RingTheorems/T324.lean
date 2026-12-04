/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingTheorems.T159
public import LeanPool.Dart.Proofs.RingTheorems.T229
public import LeanPool.Dart.Proofs.RingTheorems.T230

/-! # Database of Ring Theory logic entry 000324 -/

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- DART `LOG_000324`: "ring is dual on the left and right `<==>` ring is Kasch on the left and
right AND ring is simple-injective on the left and right".

`P91` (dual), `P81` (Kasch) and `P107` (simple-injective) are all plain `RingProperty`s
carrying DART side code `1` ("on the left and right"), i.e. `.left R ∧ .right R` per this repo's
convention.

**Chain.** `T229` (`LOG_000229`) identifies two-sided dual with "two-sided FI-injective
(`P108`) AND two-sided Kasch (`P81`)". `T159` (`LOG_000159`) upgrades FI-injective to
simple-injective (`P107`), one-sidedly; applied once at `R` and once at `Rᵐᵒᵖ` it turns the
two-sided FI-injective conjunct into two-sided simple-injective. `T230` (`LOG_000230`) is the
converse one-sided step (Kasch AND simple-injective `⟹` dual); applied at `R` and `Rᵐᵒᵖ` it
recovers two-sided duality from two-sided Kasch and two-sided simple-injective. -/
@[dart_ring_theorem]
theorem T324 : (P91.left R ∧ P91.right R) ↔
    (P81.left R ∧ P81.right R) ∧ (P107.left R ∧ P107.right R) := by
  constructor
  · intro h
    obtain ⟨⟨h108l, h108r⟩, h81l, h81r⟩ := T229.mp h
    exact ⟨⟨h81l, h81r⟩, T159 h108l, T159 (R := Rᵐᵒᵖ) h108r⟩
  · rintro ⟨⟨h81l, h81r⟩, h107l, h107r⟩
    exact ⟨T230 ⟨h81l, h107l⟩, T230 (R := Rᵐᵒᵖ) ⟨h81r, h107r⟩⟩

end DartLean
