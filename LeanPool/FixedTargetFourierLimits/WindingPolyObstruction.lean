/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic

/-! Winding Poly Obstruction for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Polynomial

namespace C153.WindingPolyObstruction

/-- A finite polynomial cannot vanish on all integer translates by a nonzero
complex step. This is the algebraic root-counting part of the winding argument;
it assumes that the root identities have already been obtained analytically. -/
theorem polynomial_eq_zero_of_integer_translate_roots
    (p : ℂ[X]) (ell step : ℂ) (hstep : step ≠ 0)
    (hroot : ∀ b : ℤ, p.IsRoot (ell + b • step)) : p = 0 := by
  have hinf : (Set.range (fun n : ℕ => ell + n • step)).Infinite :=
    (infinite_range_add_nsmul_iff ell step).2 hstep
  apply Polynomial.eq_zero_of_infinite_isRoot p
  apply hinf.mono
  rintro z ⟨n, rfl⟩
  simpa using hroot (n : ℤ)

/-- The exact additive increment from nonzero winding is nonzero. -/
theorem winding_increment_ne_zero (w : ℤ) (hw : w ≠ 0) :
    (2 * (Real.pi : ℂ) * Complex.I * (w : ℂ)) ≠ 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hwc : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hwc

/-- If analytic continuation supplies every winding translate as a root,
nonzero winding contradicts a nonzero specialized polynomial. -/
theorem impossible_all_winding_translates
    (p : ℂ[X]) (hp : p ≠ 0) (ell : ℂ) (w : ℤ) (hw : w ≠ 0)
    (hroot : ∀ b : ℤ,
      p.IsRoot (ell + b • (2 * (Real.pi : ℂ) * Complex.I * (w : ℂ)))) : False := by
  exact hp (polynomial_eq_zero_of_integer_translate_roots p ell _
    (winding_increment_ne_zero w hw) hroot)


end C153.WindingPolyObstruction
