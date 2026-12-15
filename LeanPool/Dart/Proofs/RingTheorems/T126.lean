/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P46.Def
public import LeanPool.Dart.Proofs.RingProperties.P47.Def
public import Mathlib.Algebra.Ring.GeomSum

/-! # Database of Ring Theory logic entry 000126 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000126`: "ring is π-regular `===>` ring is exchange" (Stock 1986; see also
Nicholson, *Lifting idempotents and exchange rings*, 1977).

The proof is elementary and only needs π-regularity of `b = 1 - a`:

* pick `m > 0` and `y` with `bᵐ y bᵐ = bᵐ`; then `f := bᵐ y` is an idempotent lying in `bR`
  (namely `f = b * (b^{m-1} y)`);
* `a * t = 1 - bᵐ` for `t = ∑_{i < m} bⁱ` (geometric series, since `a = 1 - b`), hence
  `(1 - f) * (a * t) = (1 - f)(1 - bᵐ) = 1 - f` because `(1 - f) bᵐ = 0`;
* `P47.right_exchange_of_complement` then produces the idempotent `g = a t (1 - f) ∈ aR` with
  `1 - g ∈ fR ⊆ bR`, which is DART's exchange condition. -/
@[dart_ring_theorem]
theorem T126 : P46 R → P47 R := by
  dsimp [P46, P47]
  intro hreg a b hab
  obtain ⟨y, m, hm, hy⟩ := hreg b
  have ha : a = 1 - b := eq_sub_of_add_eq hab
  refine P47.right_exchange_of_complement (f := b ^ m * y) (u := b ^ (m - 1) * y)
    (s := ∑ i ∈ Finset.range m, b ^ i) ?_ ?_ ?_
  · change b ^ m * y * (b ^ m * y) = b ^ m * y
    rw [← mul_assoc, hy]
  · rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
  · rw [ha, mul_neg_geom_sum, mul_sub, mul_one, sub_mul, one_mul, hy, sub_self, sub_zero]

end DartLean
