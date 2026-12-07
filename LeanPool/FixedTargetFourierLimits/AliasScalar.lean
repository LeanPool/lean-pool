/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic

/-! Alias Scalar for the selected C153 scope. -/

@[expose] public section

noncomputable section

namespace C153.AliasScalar

/-- A finite sector bound and a strict margin exclude all nonzero logarithm
aliases of a fixed nonzero exponential target. This does not prove the physical
sector inequality; that bound is an explicit premise. -/
theorem eq_of_exp_eq_and_sector_margin (ell lam : ℂ) (C : ℝ)
    (_hC : 0 ≤ C)
    (hexp : Complex.exp lam = Complex.exp ell)
    (hsector : |lam.im| ≤ C * (-lam.re))
    (hmargin : C * (-ell.re) + |ell.im| < 2 * Real.pi) :
    lam = ell := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hre : lam.re = ell.re := Complex.re_eq_re_of_cexp_eq_cexp hexp
  have him : lam.im = ell.im + (n : ℝ) * (2 * Real.pi) := by
    rw [hn]
    simp [Complex.add_im, Complex.mul_im]
  by_cases hn0 : n = 0
  · simpa [hn0] using hn
  · have habsn : (1 : ℝ) ≤ |(n : ℝ)| := by
      exact_mod_cast Int.one_le_abs hn0
    have hpi : 0 ≤ 2 * Real.pi := by positivity
    have hlarge : 2 * Real.pi ≤ |(n : ℝ) * (2 * Real.pi)| := by
      rw [abs_mul, abs_of_nonneg hpi]
      nlinarith
    have htriangle : |(n : ℝ) * (2 * Real.pi)| ≤ |lam.im| + |ell.im| := by
      have hdiff : (n : ℝ) * (2 * Real.pi) = lam.im - ell.im := by
        rw [him]
        ring
      rw [hdiff]
      simpa using (abs_sub_le lam.im 0 ell.im)
    rw [hre] at hsector
    linarith


end C153.AliasScalar
