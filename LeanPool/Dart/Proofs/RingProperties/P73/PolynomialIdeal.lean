/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.RingTheory.Ideal.Defs

/-! # `K[X]`: the polynomial extension of a left ideal

For a left ideal `K` of `R`, the polynomials over `R` all of whose coefficients lie in `K` form a
left ideal of `R[X]`. Used by `MP12_P73` (`RingProperties/P73/Meta.lean`) to convert
essentiality of `l(f)` in `R[X]`, tested against these ideals, into essentiality of `l(lc f)` back
in `R` via leading coefficients. -/

@[expose] public section

namespace DartLean



open Polynomial in
/-- `K[X]`: for a left ideal `K` of `R`, the polynomials over `R` all of whose coefficients lie
in `K` form a left ideal of `R[X]`.  (Closure under left multiplication is `Polynomial.coeff_mul`
plus `K.mul_mem_left` termwise.) -/
def polynomialIdeal {R : Type*} [Ring R] (K : Ideal R) : Ideal R[X] where
  carrier := {p : R[X] | ∀ n, p.coeff n ∈ K}
  zero_mem' n := by simp
  add_mem' hp hq n := by simpa using K.add_mem (hp n) (hq n)
  smul_mem' c p hp n := by
    rw [smul_eq_mul, coeff_mul]
    exact Submodule.sum_mem _ fun ij _ => K.mul_mem_left _ (hp ij.2)

open Polynomial in
@[simp] theorem mem_polynomialIdeal {R : Type*} [Ring R] {K : Ideal R} {p : R[X]} :
    p ∈ polynomialIdeal K ↔ ∀ n, p.coeff n ∈ K := Iff.rfl

open Polynomial in
/-- `K[X]` is nonzero as soon as `K` is: a nonzero constant of `K` sits in it. -/
theorem polynomialIdeal_ne_bot {R : Type*} [Ring R] {K : Ideal R} (hK : K ≠ ⊥) :
    polynomialIdeal K ≠ ⊥ := by
  obtain ⟨k, hk, hk0⟩ := (Submodule.ne_bot_iff K).mp hK
  refine (Submodule.ne_bot_iff _).mpr ⟨C k, fun n => ?_, ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · simpa using hk
    · simp [coeff_C, hn]
  · simpa using hk0

end DartLean
