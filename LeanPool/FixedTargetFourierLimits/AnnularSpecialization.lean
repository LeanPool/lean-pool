/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.AnnularLogLift
public import LeanPool.FixedTargetFourierLimits.GenericSpecialization

/-! Annular Specialization for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Polynomial Set
open scoped LaurentPolynomial Topology

namespace C153.AnnularSpecialization
open C153.AnnularLogLift
local notation "LP" => LaurentPolynomial ℂ

/-- Nonzero Laurent coefficients cannot vanish on an infinite set of nonzero
points. The specialization remains inside the actual continuation domain. -/
theorem exists_laurent_eval_ne_zero_in_set (c : LP) (hc : c ≠ 0)
    {S : Set ℂ} (hS : S.Infinite) (hS0 : ∀ z ∈ S, z ≠ 0) :
    ∃ z : ℂˣ, (z : ℂ) ∈ S ∧ LaurentPolynomial.eval₂ (RingHom.id ℂ) z c ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨n, p, hp⟩ := c.exists_T_pow
  have hT : (LaurentPolynomial.T (n : ℤ) : LP) ≠ 0 :=
    (LaurentPolynomial.isUnit_T (n : ℤ)).ne_zero
  have hpne : p ≠ 0 := by
    intro hp0
    have hmul : c * LaurentPolynomial.T (n : ℤ) = 0 := by simpa [hp0] using hp.symm
    exact hc ((mul_eq_zero.mp hmul).resolve_right hT)
  have hroot : {x : ℂ | p.IsRoot x}.Infinite := by
    apply hS.mono
    intro x hx
    let z : ℂˣ := Units.mk0 x (hS0 x hx)
    have hev := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) z) hp
    have hzero := h z hx
    simp only [LaurentPolynomial.eval₂_toLaurent, map_mul,
      LaurentPolynomial.eval₂_T, hzero, zero_mul] at hev
    simpa [Polynomial.IsRoot, z] using hev
  exact hpne (Polynomial.eq_zero_of_infinite_isRoot p hroot)

theorem exists_polynomial_specialization_ne_zero_in_set (F : LP[X]) (hF : F ≠ 0)
    {S : Set ℂ} (hS : S.Infinite) (hS0 : ∀ z ∈ S, z ≠ 0) :
    ∃ z : ℂˣ, (z : ℂ) ∈ S ∧ F.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) z) ≠ 0 := by
  by_contra h
  push Not at h
  have hcoeff : ∀ n : ℕ, F.coeff n = 0 := by
    intro n
    by_contra hc
    obtain ⟨z, hz, hz0⟩ := exists_laurent_eval_ne_zero_in_set (F.coeff n) hc hS hS0
    have hm := congrArg (fun p : ℂ[X] => p.coeff n) (h z hz)
    rw [Polynomial.coeff_map] at hm
    exact hz0 hm
  apply hF
  apply AddMonoidAlgebra.ext
  apply DFunLike.ext
  intro n
  simpa using hcoeff n

theorem annulus_open (ρ : ℝ) : IsOpen (annulus ρ) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

theorem annulus_ne_zero {ρ : ℝ} {z : ℂ} (hz : z ∈ annulus ρ) : z ≠ 0 := by
  intro hzero
  have hp := Real.exp_pos (-ρ)
  have hlt := hz.1
  simp [hzero] at hlt
  linarith

theorem exists_polynomial_specialization_ne_zero_annulus (F : LP[X]) (hF : F ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z : ℂˣ, (z : ℂ) ∈ annulus ρ ∧
      F.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) z) ≠ 0 := by
  apply exists_polynomial_specialization_ne_zero_in_set F hF
  · exact infinite_of_mem_nhds (1 : ℂ) ((annulus_open ρ).mem_nhds (one_mem_annulus hρ))
  · exact fun _ hz => annulus_ne_zero hz

theorem log_mem_strip {ρ : ℝ} {z : ℂ} (hz : z ∈ annulus ρ) :
    Complex.log z ∈ strip ρ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr (annulus_ne_zero hz)
  change -ρ < (Complex.log z).re ∧ (Complex.log z).re < ρ
  rw [Complex.log_re]
  constructor
  · apply Real.exp_lt_exp.mp
    simpa [Real.exp_log hn] using hz.1
  · apply Real.exp_lt_exp.mp
    simpa [Real.exp_log hn] using hz.2

end C153.AnnularSpecialization
