/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P52.Def
public import LeanPool.Dart.Proofs.RingProperties.P47.Def

/-! # Database of Ring Theory logic entry 000134 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- Conjugates of an idempotent by a unit are idempotent: if `x * x = x` then `u * x * u⁻¹` is
idempotent. -/
theorem T134_conj_idem (U : Rˣ) (x : R) (hx : x * x = x) :
    ((U : R) * x * (↑U⁻¹ : R)) * ((U : R) * x * (↑U⁻¹ : R)) = (U : R) * x * (↑U⁻¹ : R) := by
  have hvU : (↑U⁻¹ : R) * (U : R) = 1 := U.inv_mul
  calc ((U : R) * x * (↑U⁻¹ : R)) * ((U : R) * x * (↑U⁻¹ : R))
      = (U : R) * x * ((↑U⁻¹ : R) * (U : R)) * x * (↑U⁻¹ : R) := by
        simp only [mul_assoc]
    _ = (U : R) * x * (↑U⁻¹ : R) := by
        rw [hvU, mul_one, mul_assoc (U : R) x x, hx]

/-- DART's `LOG_000134`: "ring is clean ===> ring is exchange".

This is Nicholson's classical result (*Lifting idempotents and exchange rings*, Trans. AMS 229
(1977), Prop. 1.8). Both `P52` (clean) and `P47` (exchange) are `SymmetricRingProperty`s, so the
statement is `P52 R → P47 R` with no sidedness suffix.

The proof is completely elementary, given the right witnesses. Let `a + b = 1` and write `a = e + u`
with `e` idempotent, `u` a unit, `v = u⁻¹`, `f = 1 - e`. Then

* `a * f = (e + u) * f = u * f` (because `e * f = 0`), and
* `b * e = (1 - e - u) * e = -(u * e)` (because `f * e = 0`),

so with `r := f * v` and `s := -(e * v)` we get `a * r = u * f * v` and `b * s = u * e * v`. Both
are unit-conjugates of idempotents, hence idempotent, and they sum to `u * (f + e) * v = u * v = 1`.
Module-theoretically this is the decomposition `R = u f R ⊕ u e R` with `u f R = a f R ⊆ a R` and
`u e R = -(b e) R ⊆ b R`. -/
@[dart_ring_theorem]
theorem T134 : P52 R → P47 R := by
  dsimp [P52, P47]
  intro h a b hab
  obtain ⟨e, u, he, hu, ha⟩ := h a
  obtain ⟨U, rfl⟩ := hu
  have hUv : (U : R) * (↑U⁻¹ : R) = 1 := U.mul_inv
  -- `b = 1 - (e + u)`.
  have hb : b = 1 - (e + (U : R)) := by
    rw [← ha]; exact eq_sub_of_add_eq' hab
  have he0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  have h0e : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
  have hff : (1 - e) * (1 - e) = 1 - e := by rw [mul_sub, mul_one, h0e, sub_zero]
  -- `a * ((1 - e) * v) = u * (1 - e) * v`.
  have hA : a * ((1 - e) * (↑U⁻¹ : R)) = (U : R) * (1 - e) * (↑U⁻¹ : R) := by
    rw [← mul_assoc, ha, add_mul, he0, zero_add]
  -- `b * (-(e * v)) = u * e * v`.
  have hbe : b * e = -((U : R) * e) := by
    rw [hb, sub_mul, add_mul, one_mul, he.eq, sub_add_eq_sub_sub, sub_self, zero_sub]
  have hB : b * (-(e * (↑U⁻¹ : R))) = (U : R) * e * (↑U⁻¹ : R) := by
    rw [mul_neg, ← mul_assoc, hbe, neg_mul, neg_neg]
  refine ⟨(1 - e) * (↑U⁻¹ : R), -(e * (↑U⁻¹ : R)), ?_, ?_, ?_⟩
  · rw [hA]; exact T134_conj_idem U (1 - e) hff
  · rw [hB]; exact T134_conj_idem U e he.eq
  · rw [hA, hB, ← add_mul, ← mul_add, sub_add_cancel, mul_one, hUv]

end DartLean
