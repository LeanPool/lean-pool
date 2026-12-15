/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic

/-! Generic Specialization for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Polynomial
open scoped LaurentPolynomial

namespace C153.GenericSpecialization

local notation "LP" => LaurentPolynomial ℂ

/-- A nonzero complex Laurent polynomial has a nonzero specialization at some
nonzero complex point. The point is chosen after the polynomial. -/
theorem exists_laurent_eval_ne_zero (c : LP) (hc : c ≠ 0) :
    ∃ z : ℂˣ, LaurentPolynomial.eval₂ (RingHom.id ℂ) z c ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨n, p, hp⟩ := c.exists_T_pow
  have hT : (LaurentPolynomial.T (n : ℤ) : LP) ≠ 0 :=
    (LaurentPolynomial.isUnit_T (n : ℤ)).ne_zero
  have hpne : p ≠ 0 := by
    intro hp0
    have hmul : c * LaurentPolynomial.T (n : ℤ) = 0 := by
      simpa [hp0] using hp.symm
    exact hc ((mul_eq_zero.mp hmul).resolve_right hT)
  have hroot : {x : ℂ | p.IsRoot x}.Infinite := by
    have hinf : Set.Infinite ({(0 : ℂ)}ᶜ) :=
      (Set.finite_singleton (0 : ℂ)).infinite_compl
    apply hinf.mono
    intro x hx
    have hx0 : x ≠ 0 := by simpa using hx
    let z : ℂˣ := Units.mk0 x hx0
    have hev := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) z) hp
    have hzero := h z
    simp only [LaurentPolynomial.eval₂_toLaurent, map_mul,
      LaurentPolynomial.eval₂_T, hzero, zero_mul] at hev
    simpa [Polynomial.IsRoot, z] using hev
  exact hpne (Polynomial.eq_zero_of_infinite_isRoot p hroot)

/-- A nonzero polynomial with Laurent coefficients remains nonzero after
specialization at some nonzero complex Fourier point. In particular no
monicity or nonvanishing at `z = 1` is assumed. -/
theorem exists_polynomial_specialization_ne_zero (F : LP[X]) (hF : F ≠ 0) :
    ∃ z : ℂˣ, F.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) z) ≠ 0 := by
  by_contra h
  push Not at h
  have hcoeff : ∀ n : ℕ, F.coeff n = 0 := by
    intro n
    by_contra hc
    obtain ⟨z, hz⟩ := exists_laurent_eval_ne_zero (F.coeff n) hc
    have hm := congrArg (fun p : ℂ[X] => p.coeff n) (h z)
    rw [Polynomial.coeff_map] at hm
    exact hz hm
  apply hF
  apply AddMonoidAlgebra.ext
  apply DFunLike.ext
  intro n
  simpa using hcoeff n


end C153.GenericSpecialization
