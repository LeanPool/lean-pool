/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P155.Def
public import LeanPool.Dart.RingProperties.P40.Def

public import Mathlib.Algebra.Ring.Idempotent

/-! # Database of Ring Theory logic entry 000576 -/

@[expose] public section

universe u

namespace DartLean

open Polynomial

variable {R : Type u} [Ring R]

/-- The single Armendariz application used twice in `T576`.

Given `u v c : R` with `u * v = 0`, `u * c = c`, `c * v = c` and `c * c = 0`, the two
polynomials `f = C u + C c * X` and `g = C v + C (-c) * X` satisfy `f * g = 0`
(the three coefficients of the product are `u * v = 0`, `u * (-c) + c * v = -c + c = 0` and
`c * (-c) = 0`). The Armendariz condition then forces `f.coeff 0 * g.coeff 1 = u * (-c) = -c`
to vanish, i.e. `c = 0`. -/
theorem T576_aux (h : ∀ f g : R[X], f * g = 0 → ∀ i j : ℕ, f.coeff i * g.coeff j = 0)
    (u v c : R) (huv : u * v = 0) (hu : u * c = c) (hv : c * v = c) (hc : c * c = 0) :
    c = 0 := by
  have key : (C u + C c * X : R[X]) * (C v + C (-c) * X)
      = C (u * v) + C (u * -c + c * v) * X + C (c * -c) * X ^ 2 := by
    simp only [add_mul, mul_add, mul_assoc, X_mul, map_add, map_mul, sq, add_assoc,
      add_left_comm]
  have hfg : (C u + C c * X : R[X]) * (C v + C (-c) * X) = 0 := by
    rw [key, huv, mul_neg, mul_neg, hu, hv, hc, neg_add_cancel, neg_zero]
    simp
  have := h _ _ hfg 0 1
  simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_zero, coeff_X_one, mul_zero, mul_one,
    add_zero, ite_eq_left, one_ne_zero] at this
  simpa [mul_neg, hu] using this

/-- DART `LOG_000576`: *"ring is Armendariz ===> ring is Abelian."*

Both `PROP_000155` (Armendariz) and `PROP_000040` (Abelian: every idempotent is central) are
`SymmetricRingProperty`s here, so no handedness question arises — the statement is two-sided on
both ends and matches DART's side codes exactly.

**Proof.** Let `e` be idempotent and `x` arbitrary; write `c = e * x * (1 - e)` and
`d = (1 - e) * x * e`. Each of these is a "corner" element: `e * c = c`, `c * (1 - e) = c`,
`c * c = 0` (because `(1 - e) * e = 0`), and symmetrically for `d`. `T576_aux` applies the
Armendariz hypothesis to the pair
`f = C e + C c * X`, `g = C (1 - e) + C (-c) * X` (resp. `f = C (1 - e) + C d * X`,
`g = C e + C (-d) * X`), whose product is `0`, and reads off `f.coeff 0 * g.coeff 1 = -c = 0`.
So `c = d = 0`, i.e. `e * x = e * x * e = x * e`.

**Content.** Real content — the Armendariz hypothesis is genuinely used (twice), on polynomials
of degree 1 whose vanishing product is *not* coefficientwise trivial. The argument uses
no commutativity, no `Nontrivial R` (in the zero ring everything is `0` and
both sides hold), no finiteness. -/
@[dart_ring_theorem]
theorem T576 : P155 R → P40 R := by
  dsimp [P155, P40]
  intro h e he x
  have he' : e * e = e := he
  have hes : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he', sub_self]
  have hse : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he', sub_self]
  have hss : (1 - e) * (1 - e) = 1 - e := IsIdempotentElem.one_sub he
  -- `e * x * (1 - e) = 0`
  have h1 : e * x * (1 - e) = 0 := by
    refine T576_aux h e (1 - e) _ hes ?_ ?_ ?_
    · rw [← mul_assoc, ← mul_assoc, he']
    · rw [mul_assoc, hss]
    · have hrw : e * x * (1 - e) * (e * x * (1 - e))
          = e * x * ((1 - e) * e) * (x * (1 - e)) := by simp only [mul_assoc]
      rw [hrw, hse]
      simp
  -- `(1 - e) * x * e = 0`
  have h2 : (1 - e) * x * e = 0 := by
    refine T576_aux h (1 - e) e _ hse ?_ ?_ ?_
    · rw [← mul_assoc, ← mul_assoc, hss]
    · rw [mul_assoc, he']
    · have hrw : (1 - e) * x * e * ((1 - e) * x * e)
          = (1 - e) * x * (e * (1 - e)) * (x * e) := by simp only [mul_assoc]
      rw [hrw, hes]
      simp
  rw [mul_sub, mul_one, sub_eq_zero] at h1
  rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h2
  rw [h1, h2]

end DartLean
