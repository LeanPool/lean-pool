/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Tactic.TypeStar

/-!
# General spectral-radius identities

This file collects spectral-radius facts for elements of complex Banach algebras, and the
passage from eigenvalue bounds to spectral-radius bounds for endomorphisms of
finite-dimensional complex normed spaces.

## Main statements

* `IsIdempotentElem.spectralRadius_eq_one_of_ne_zero`: a nonzero idempotent has spectral
  radius one.
* `spectralRadius_le_of_forall_eigenvalue_nnnorm_le`,
  `spectralRadius_le_one_of_forall_eigenvalue_norm_le_one`: a bound on the eigenvalues of
  an endomorphism of a finite-dimensional space bounds its spectral radius.
-/

@[expose] public section

open scoped ENNReal NNReal Pointwise

namespace IsIdempotentElem

/-- A nonzero idempotent in a complex Banach algebra has spectral radius one. -/
theorem spectralRadius_eq_one_of_ne_zero
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {a : A} (ha : IsIdempotentElem a) (ha_ne : a ≠ 0) :
    spectralRadius ℂ a = 1 := by
  have hone : (1 : ℂ) ∈ spectrum ℂ a := by
    rw [spectrum.mem_iff]
    simp only [map_one]
    intro hunit
    apply ha_ne
    apply hunit.mul_left_cancel
    calc
      (1 - a) * a = 0 := by rw [sub_mul, one_mul, ha.eq, sub_self]
      _ = (1 - a) * 0 := by rw [mul_zero]
  apply le_antisymm
  · rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz => ?_
    have hz' : z = 0 ∨ z = 1 := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
        ha.spectrum_subset ℂ hz
    rcases hz' with rfl | rfl <;> norm_num
  · rw [spectralRadius_eq_of_unital]
    calc
      (1 : ℝ≥0∞) = ‖(1 : ℂ)‖ₑ := by simp
      _ ≤ _ := le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ a) => ‖z‖ₑ) 1 hone

/-- An idempotent with spectral radius below one is zero. -/
theorem eq_zero_of_spectralRadius_lt_one
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {a : A} (ha : IsIdempotentElem a) (h : spectralRadius ℂ a < 1) :
    a = 0 := by
  by_contra ha_ne
  rw [ha.spectralRadius_eq_one_of_ne_zero ha_ne] at h
  exact (lt_irrefl 1) h

end IsIdempotentElem

/-- If every eigenvalue of a linear endomorphism of a finite-dimensional complex normed space
has `nnnorm` at most `c`, then its spectral radius (computed after transport to the induced
continuous linear map) is at most `c`.

This is the norm-agnostic passage from an algebraic eigenvalue bound to a
spectral-radius bound. -/
theorem spectralRadius_le_of_forall_eigenvalue_nnnorm_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (E : V →ₗ[ℂ] V) (c : ℝ≥0)
    (h : ∀ μ, Module.End.HasEigenvalue E μ → ‖μ‖₊ ≤ c) :
    spectralRadius ℂ (Module.End.toContinuousLinearMap V E) ≤ c := by
  have hSpec : spectrum ℂ (Module.End.toContinuousLinearMap V E) = spectrum ℂ E :=
    AlgEquiv.spectrum_eq (Module.End.toContinuousLinearMap V) E
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ ↦ ?_
  have hμE : μ ∈ spectrum ℂ E := hSpec ▸ hμ
  have hEig : Module.End.HasEigenvalue E μ := Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμE
  exact_mod_cast h μ hEig

/-- If every eigenvalue of a linear endomorphism of a finite-dimensional complex normed space
has modulus at most one, then its spectral radius (computed after transport to the induced
continuous linear map) is at most one.

This is the norm-agnostic step of Wolf Proposition 6.1's spectral-radius conclusion: only the
algebraic fact `spectrum = eigenvalues` and the identification of `spectrum` along the
`AlgEquiv` to continuous linear maps are used, so the same argument serves any choice of
operator norm on `V`. -/
theorem spectralRadius_le_one_of_forall_eigenvalue_norm_le_one
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (E : V →ₗ[ℂ] V) (h : ∀ μ, Module.End.HasEigenvalue E μ → ‖μ‖ ≤ 1) :
    spectralRadius ℂ (Module.End.toContinuousLinearMap V E) ≤ 1 :=
  spectralRadius_le_of_forall_eigenvalue_nnnorm_le E 1 fun μ hμ ↦ by
    exact_mod_cast h μ hμ
