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

namespace T126Aux

variable {R : Type*} [Ring R]

/-- The elementary core of "π-regular ⟹ exchange" (and of "semiregular ⟹ exchange").

Given an idempotent `f` lying in `b * R` (witnessed by `b * u = f`) such that
`1 - f` is "invertible against `a` on the right" (`(1 - f) * (a * s) = 1 - f`), the element
`g := a * s * (1 - f)` is an idempotent of `a * R` whose complement `1 - g` lies in
`f * R ⊆ b * R`. That is exactly DART's exchange condition for the pair `(a, b)`. -/
theorem exchange_core {a b f s u : R}
    (hf : IsIdempotentElem f) (hu : b * u = f) (key : (1 - f) * (a * s) = 1 - f) :
    ∃ r w : R, IsIdempotentElem (a * r) ∧ IsIdempotentElem (b * w) ∧ a * r + b * w = 1 := by
  have hff : IsIdempotentElem (1 - f) := IsIdempotentElem.one_sub hf
  -- `g = a * (s * (1 - f))` is idempotent.
  have hg : IsIdempotentElem (a * (s * (1 - f))) := by
    change a * (s * (1 - f)) * (a * (s * (1 - f))) = a * (s * (1 - f))
    have hre : a * (s * (1 - f)) * (a * (s * (1 - f)))
        = a * s * ((1 - f) * (a * s)) * (1 - f) := by
      simp only [mul_assoc]
    rw [hre, key, mul_assoc (a * s), hff, mul_assoc]
  -- `(1 - f) * (1 - g) = 0`, i.e. `1 - g = f * (1 - g)`.
  have h1 : (1 - f) * (a * (s * (1 - f))) = 1 - f := by
    rw [show a * (s * (1 - f)) = a * s * (1 - f) by rw [mul_assoc], ← mul_assoc, key, hff]
  have hgf : f * (1 - a * (s * (1 - f))) = 1 - a * (s * (1 - f)) := by
    have hz : (1 - f) * (1 - a * (s * (1 - f))) = 0 := by
      rw [mul_sub, mul_one, h1, sub_self]
    rw [sub_mul, one_mul, sub_eq_zero] at hz
    exact hz.symm
  have hbw : b * (u * (1 - a * (s * (1 - f)))) = 1 - a * (s * (1 - f)) := by
    rw [← mul_assoc, hu, hgf]
  refine ⟨s * (1 - f), u * (1 - a * (s * (1 - f))), hg, ?_, ?_⟩
  · rw [hbw]
    exact IsIdempotentElem.one_sub hg
  · rw [hbw, add_sub_cancel]

end T126Aux

variable {R : Type*} [Ring R]

/-- DART `LOG_000126`: "ring is π-regular `===>` ring is exchange" (Stock 1986; see also
Nicholson, *Lifting idempotents and exchange rings*, 1977).

The proof is elementary and only needs π-regularity of `b = 1 - a`:

* pick `m > 0` and `y` with `bᵐ y bᵐ = bᵐ`; then `f := bᵐ y` is an idempotent lying in `bR`
  (namely `f = b * (b^{m-1} y)`);
* `a * t = 1 - bᵐ` for `t = ∑_{i < m} bⁱ` (geometric series, since `a = 1 - b`), hence
  `(1 - f) * (a * t) = (1 - f)(1 - bᵐ) = 1 - f` because `(1 - f) bᵐ = 0`;
* `T126Aux.exchange_core` then produces the idempotent `g = a t (1 - f) ∈ aR` with
  `1 - g ∈ fR ⊆ bR`, which is DART's exchange condition. -/
@[dart_ring_theorem]
theorem T126 : P46 R → P47 R := by
  dsimp [P46, P47]
  intro hreg a b hab
  obtain ⟨y, m, hm, hy⟩ := hreg b
  have ha : a = 1 - b := eq_sub_of_add_eq hab
  refine T126Aux.exchange_core (f := b ^ m * y) (u := b ^ (m - 1) * y)
    (s := ∑ i ∈ Finset.range m, b ^ i) ?_ ?_ ?_
  · change b ^ m * y * (b ^ m * y) = b ^ m * y
    rw [← mul_assoc, hy]
  · rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
  · rw [ha, mul_neg_geom_sum, mul_sub, mul_one, sub_mul, one_mul, hy, sub_self, sub_zero]

end DartLean
