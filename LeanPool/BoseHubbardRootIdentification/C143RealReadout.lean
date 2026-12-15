/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ReadoutOperators

/-!
# Real expectations of the literal C143 quadratures

The complex Hilbert-space means are exactly the inclusions of their real
parts, so equality of the two real measured numbers is sufficient.
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace AbPhLean.C143Readout
open C143OccupationHilbert

universe u
variable {V : Type u}

/-- Both literal bounded readouts have real means in every Hilbert vector. -/
theorem quadrature_expectation_im_zero (B : ℕ) (x : Hilbert V) :
    (⟪x, qB B x⟫_ℂ).im = 0 ∧ (⟪x, pB B x⟫_ℂ).im = 0 := by
  have hs : conj (scale B) = scale B := by
    rw [scale, map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal]
  have hsIm : (scale B).im = 0 := by
    have h := congrArg Complex.im hs
    simp only [Complex.conj_im] at h
    linarith
  have ha : ⟪x, (aB B).adjoint x⟫_ℂ = conj ⟪x, aB B x⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
  constructor
  · change (⟪x, scale B • (aB B x + (aB B).adjoint x)⟫_ℂ).im = 0
    rw [inner_smul_right, inner_add_right, ha]
    rw [Complex.mul_im, Complex.add_im, Complex.conj_im, hsIm]
    ring
  · change (⟪x, (Complex.I * scale B) • ((aB B).adjoint x - aB B x)⟫_ℂ).im = 0
    rw [inner_smul_right, inner_sub_right, ha]
    have hphase : (Complex.I * scale B).re = 0 := by
      rw [Complex.mul_re, Complex.I_re, Complex.I_im, hsIm]
      ring
    rw [Complex.mul_im, hphase, Complex.sub_re, Complex.conj_re]
    ring

/-- Exact conversion from the real observations to the complex history means. -/
theorem quadrature_expectation_eq_ofReal (B : ℕ) (x : Hilbert V) :
    ⟪x, qB B x⟫_ℂ = ((⟪x, qB B x⟫_ℂ).re : ℂ) ∧
    ⟪x, pB B x⟫_ℂ = ((⟪x, pB B x⟫_ℂ).re : ℂ) := by
  obtain ⟨hq, hp⟩ := quadrature_expectation_im_zero B x
  exact ⟨Complex.ext rfl hq, Complex.ext rfl hp⟩


end AbPhLean.C143Readout
