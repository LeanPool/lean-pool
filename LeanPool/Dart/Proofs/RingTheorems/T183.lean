/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P10.Def
public import LeanPool.Dart.Proofs.RingProperties.P11.Def

public import Mathlib.Tactic.Ring.RingNF

/-! # Database of Ring Theory logic entry 000183 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000183`: commutative AND semiprime ⟹ reduced.

`P1 R` is `IsMulCommutative R`, `P11 R` is this repo's elementwise form of semiprimeness
(`∀ a, (∀ r, a * r * a = 0) → a = 0`), and `P10 R` is `IsReduced R`.

The content is the standard fact that a commutative semiprime ring has no nonzero nilpotents.
Given `x ^ (n + 2) = 0`, commutativity rewrites `x ^ (n + 1) * r * x ^ (n + 1)` as
`x ^ (n + 2) * x ^ n * r = 0`, so semiprimeness drops the nilpotency index by one; iterating
down to `x ^ 1 = 0` gives `x = 0`. (The `n = 0` case of `IsNilpotent` is `x ^ 0 = 1 = 0`, i.e.
the zero ring, where `x = 0` anyway.)

All three properties are `SymmetricRingProperty`, matching DART's `symmetric` marking, so the
statement transports to `Rᵐᵒᵖ` unchanged and no separate right-handed version is needed. -/
@[dart_ring_theorem]
theorem T183 : P1 R ∧ P11 R → P10 R := by
  dsimp [P1, P10, P11]
  rintro ⟨hcomm, hsemi⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  -- Semiprimeness lets us decrease the nilpotency index by one.
  have key : ∀ (n : ℕ) (x : R), x ^ (n + 1) = 0 → x = 0 := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ m ih =>
      intro x hx
      refine ih x (hsemi (x ^ (m + 1)) fun r ↦ ?_)
      have h : x ^ (m + 1) * r * x ^ (m + 1) = x ^ (m + 2) * x ^ m * r := by ring
      rw [h, hx, zero_mul, zero_mul]
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := hx
  cases n with
  | zero => rw [pow_zero] at hn; rw [← one_mul x, hn, zero_mul]
  | succ n => exact key n x hn

end DartLean
