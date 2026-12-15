/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P46.Def
public import LeanPool.Dart.Proofs.RingProperties.P49.Def
public import Mathlib.Algebra.Ring.GeomSum

import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import TauCeti.RingTheory.Jacobson.Basic

/-! # Database of Ring Theory logic entry 000127 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

namespace T127Aux

/-- An idempotent lying in the Jacobson radical is `0`: `1 - e` is a unit and `e * (1 - e) = 0`. -/
theorem eq_zero_of_idem_mem_jacobson {e : R} (he : IsIdempotentElem e)
    (hmem : e ∈ Ring.jacobson R) : e = 0 := by
  have hu : IsUnit (1 - e) := by
    have := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp (neg_mem hmem) 1
    rw [one_mul] at this
    rwa [← sub_eq_add_neg] at this
  exact (hu.mul_left_eq_zero).mp (IsIdempotentElem.mul_one_sub_self he)

end T127Aux

/-- DART `LOG_000127`: "ring is π-regular `===>` ring is Zorn".

"Zorn" (`P49`) is, in this repo, `I_0` (`P48`: every left ideal not contained in `J(R)`
contains a nonzero idempotent) together with nilness of `J(R)`. Both halves are elementary
consequences of π-regularity:

* **`J(R)` is nil.** For `w ∈ J(R)` pick `n > 0` and `x` with `wⁿ x wⁿ = wⁿ`. Then
  `e := wⁿ x` is an idempotent lying in the (two-sided) ideal `J(R)`, so `e = 0`
  (`1 - e` is a unit and `e(1-e) = 0`), whence `wⁿ = e wⁿ = 0`.

* **`I_0`.** Let `I ⊄ J(R)` and pick `a ∈ I \ J(R)`. By the left-handed description of the
  Jacobson radical there is a `y` with `1 + y a` not even left invertible; put `d := (-y) * a`,
  so `1 - d = 1 + y a`. Then no power of `d` vanishes, since `dⁿ = 0` would make
  `∑_{i<n} dⁱ` a left inverse of `1 - d`. Choosing `n > 0` and `x` with `dⁿ x dⁿ = dⁿ`,
  the element `e := x dⁿ` is idempotent, is nonzero (`e = 0` forces `dⁿ = dⁿ e = 0`), and lies
  in `I` because `dⁿ = d^{n-1} (-y) a` ends in `a` and `I` is a left ideal. -/
@[dart_ring_theorem]
theorem T127 : P46 R → P49 R := by
  dsimp [P46, P49, P48]
  intro hreg
  refine ⟨?_, ?_⟩
  · -- `I_0`
    intro I hI
    obtain ⟨a, haI, haJ⟩ : ∃ a ∈ I, a ∉ Ring.jacobson R := by
      by_contra hc
      push Not at hc
      exact hI hc
    -- `a ∉ J(R)` gives a `y` with `1 + y * a` not left invertible.
    obtain ⟨y, hy⟩ : ∃ y : R, ¬ ∃ z : R, z * (1 + y * a) = 1 := by
      by_contra hc
      push Not at hc
      refine haJ ?_
      rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
      intro y
      obtain ⟨z, hz⟩ := hc y
      refine ⟨z, ?_⟩
      rw [Ideal.mem_bot, ← hz]
      noncomm_ring
    obtain ⟨d, hd⟩ : ∃ d : R, d = (-y) * a := ⟨_, rfl⟩
    have hd1 : 1 - d = 1 + y * a := by rw [hd]; noncomm_ring
    -- No power of `d` is zero.
    have hdn : ∀ k : ℕ, d ^ k ≠ 0 := by
      intro k hk
      refine hy ⟨∑ i ∈ Finset.range k, d ^ i, ?_⟩
      rw [← hd1, geom_sum_mul_neg, hk, sub_zero]
    obtain ⟨x, n, hn, hx⟩ := hreg d
    refine ⟨x * d ^ n, ?_, ?_, ?_⟩
    · -- `x * dⁿ ∈ I`, since `dⁿ` ends in the factor `a`.
      have hrw : x * d ^ n = (x * d ^ (n - 1) * (-y)) * a := by
        rw [show n = (n - 1) + 1 by omega, pow_succ, hd]
        noncomm_ring
      rw [hrw]
      exact Ideal.mul_mem_left _ _ haI
    · change x * d ^ n * (x * d ^ n) = x * d ^ n
      rw [show x * d ^ n * (x * d ^ n) = x * (d ^ n * x * d ^ n) by simp only [mul_assoc], hx]
    · intro h0
      exact hdn n (by rw [← hx, mul_assoc, h0, mul_zero])
  · -- `J(R)` is nil.
    intro w hw
    obtain ⟨x, n, hn, hx⟩ := hreg w
    have hwn : w ^ n ∈ Ring.jacobson R := Ideal.pow_mem_of_mem _ hw n hn
    have hidem : IsIdempotentElem (w ^ n * x) := by
      change w ^ n * x * (w ^ n * x) = w ^ n * x
      rw [← mul_assoc, hx]
    have h0 : w ^ n * x = 0 :=
      T127Aux.eq_zero_of_idem_mem_jacobson hidem (Ideal.mul_mem_right _ _ hwn)
    exact ⟨n, by rw [← hx, h0, zero_mul]⟩

end DartLean
