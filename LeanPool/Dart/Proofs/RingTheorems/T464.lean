/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.Proofs.RingProperties.P89.Def

/-! # Database of Ring Theory logic entry 000464 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- The left half of `T464`: a domain satisfies the ACC on left annihilators.

In a domain there are only **two** left annihilators: `l.ann X = R` when `X ⊆ {0}`, and
`l.ann X = {0}` otherwise (if some nonzero `x ∈ X` then `a * x = 0` forces `a = 0`). So the
poset of left annihilators is the two-element chain `{0} < R` and every chain stabilises after
at most one step. -/
private theorem T464_left : P8 R → P89.left R := by
  dsimp [P8, P89]
  intro hdom f hann hmono
  have := hdom
  by_cases hu : ∃ k, (1 : R) ∈ f k
  · -- `1` annihilates `X`, so every element of `X` is `0` and `f k` is all of `R`.
    obtain ⟨k, hk⟩ := hu
    obtain ⟨X, hX⟩ := hann k
    rw [hX] at hk
    simp only [Set.mem_ofPred_eq, one_mul] at hk
    refine ⟨k, fun a _ => ?_⟩
    rw [hX]
    simp only [Set.mem_ofPred_eq]
    intro x hx
    rw [hk x hx, mul_zero]
  · -- No `f n` contains `1`, so each is the annihilator of a set containing a nonzero element,
    -- hence is `{0}`; and `0 ∈ f 0` always.
    push Not at hu
    obtain ⟨X, hX⟩ := hann 0
    obtain ⟨Y, hY⟩ := hann 1
    have h1 : (1 : R) ∉ f 1 := hu 1
    rw [hY] at h1
    simp only [Set.mem_ofPred_eq, one_mul, not_forall] at h1
    obtain ⟨x, hxY, hx0⟩ := h1
    refine ⟨0, fun a ha => ?_⟩
    rw [hY] at ha
    simp only [Set.mem_ofPred_eq] at ha
    have ha0 : a = 0 := by
      rcases mul_eq_zero.mp (ha x hxY) with h | h
      · exact h
      · exact absurd h hx0
    subst ha0
    rw [hX]
    simp only [Set.mem_ofPred_eq]
    intro y _
    exact zero_mul y

/-- DART's `LOG_000464`: "ring is domain ===> ring is ACC annihilator on the left and right".

`P8` ("domain") is a `SymmetricRingProperty`; `P89` ("ACC annihilator") is a plain
`RingProperty` formalized on the left per this repo's convention, and DART asserts the
conclusion on **both** sides (side code 1), so the conclusion is
`P89.left R ∧ P89.right R`.  The right half comes for free by instantiating the (generic-in-`R`)
left half at `Rᵐᵒᵖ`, which is a domain because `P8` is symmetric.
-/
@[dart_ring_theorem]
theorem T464 : P8 R → P89.left R ∧ P89.right R :=
  fun h => ⟨T464_left h, T464_left (P8.symmetric h)⟩

end DartLean
