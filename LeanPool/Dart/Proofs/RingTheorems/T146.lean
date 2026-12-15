/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P40.Def
public import LeanPool.Dart.RingProperties.P41.Def

import Mathlib.Tactic.NoncommRing

/-! # Database of Ring Theory logic entry 000146 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000146`: "ring is Abelian ===> ring is Dedekind finite".

If every idempotent of `R` is central then `R` is Dedekind finite: given `a * b = 1`, the element
`e := 1 - b * a` is idempotent, hence central, and then
`e = e * (a * b) = (e * a) * b = (a * e) * b = (a - a * b * a) * b = 0`, so `b * a = 1`. -/
@[dart_ring_theorem]
theorem T146 : P40 R → P41 R := by
  dsimp [P40, P41]
  intro habelian
  refine ⟨fun {a b} hab ↦ ?_⟩
  -- `b * a` is idempotent, since `(ba)(ba) = b(ab)a = ba`.
  have hba : b * a * (b * a) = b * a := by
    calc b * a * (b * a) = b * (a * b) * a := by noncomm_ring
      _ = b * a := by rw [hab, mul_one]
  -- Hence so is `e := 1 - b * a`.
  have he : IsIdempotentElem (1 - b * a) := by
    change (1 - b * a) * (1 - b * a) = 1 - b * a
    calc (1 - b * a) * (1 - b * a)
        = 1 - b * a - b * a + b * a * (b * a) := by noncomm_ring
      _ = 1 - b * a := by rw [hba]; noncomm_ring
  -- Abelian-ness makes `e` central; but `a * e = a - (a * b) * a = 0`.
  have hcentral : (1 - b * a) * a = a * (1 - b * a) := habelian _ he a
  have hzero : a * (1 - b * a) = 0 := by
    calc a * (1 - b * a) = a - a * b * a := by noncomm_ring
      _ = a - a := by rw [hab, one_mul]
      _ = 0 := sub_self a
  -- So `e = e * 1 = e * (a * b) = (e * a) * b = (a * e) * b = 0`.
  have hE : (1 : R) - b * a = 0 := by
    calc (1 : R) - b * a = (1 - b * a) * (a * b) := by rw [hab, mul_one]
      _ = ((1 - b * a) * a) * b := by rw [mul_assoc]
      _ = (a * (1 - b * a)) * b := by rw [hcentral]
      _ = 0 := by rw [hzero, zero_mul]
  exact (sub_eq_zero.mp hE).symm

end DartLean
