/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.Native

/-! # The weighted stencil on the slow spatial scale -/

@[expose] public section

namespace C19SchrodingerPoisson

open LeanDirac C19Core.CoarseGraining Complex
noncomputable section

variable {Site : Type}

theorem stencil_re (g : C19Lattice Site) (a : Profile Site) (i : Site) :
    (stencil g a i).re = spring g (fun j => (a j).re) i := by
  simp [spectralRulerForce, spring, Complex.real_smul, Complex.mul_re, Finset.mul_sum, mul_assoc]

theorem stencil_im (g : C19Lattice Site) (a : Profile Site) (i : Site) :
    (stencil g a i).im = spring g (fun j => (a j).im) i := by
  simp [spectralRulerForce, spring, Complex.real_smul, Complex.mul_im, Finset.mul_sum, mul_assoc]

/-- Complex Laplacian built from the real and imaginary Hessian traces. -/
def lapTrace (realHessian imagHessian : Hessian) : ℂ :=
  ⟨C19Core.CoarseGraining.trace realHessian, C19Core.CoarseGraining.trace imagHessian⟩

theorem stencil_taylor (g : C19Lattice Site) (eps Mr Mi : ℝ) (a : Profile Site)
    (Hr Hi : Site → Hessian) (i : Site)
    (hre : SpatialTaylor g eps Mr (fun j => (a j).re) Hr)
    (him : SpatialTaylor g eps Mi (fun j => (a j).im) Hi) :
    ‖stencil g a i - ((12 * eps ^ 2 : ℝ) : ℂ) * lapTrace (Hr i) (Hi i)‖ ≤
      24 * (Mr + Mi) * eps ^ 4 := by
  have hr := spring_consistency g eps Mr _ Hr hre i
  have hi := spring_consistency g eps Mi _ Hi him i
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    stencil_re, stencil_im, lapTrace, add_zero]
  calc
    _ ≤ 24 * Mr * eps ^ 4 + 24 * Mi * eps ^ 4 := add_le_add hr hi
    _ = _ := by ring

/-- Time, space and force estimates use the same amplitude parameter e. -/
def scaledStencil (g : C19Lattice Site) (e : ℝ) (A : Profile Site) (i : Site) : ℂ :=
  stencil g A i / (e : ℂ)

theorem stencil_eq_scaled (g : C19Lattice Site) {e : ℝ} (he : e ≠ 0)
    (A : Profile Site) (i : Site) :
    stencil g A i = (e : ℂ) * scaledStencil g e A i := by
  unfold scaledStencil
  have heC : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he
  field_simp [heC]

theorem scaled_stencil_taylor (g : C19Lattice Site) {eps : ℝ} (heps : eps ≠ 0)
    (Mr Mi : ℝ) (a : Profile Site) (Hr Hi : Site → Hessian) (i : Site)
    (hre : SpatialTaylor g eps Mr (fun j => (a j).re) Hr)
    (him : SpatialTaylor g eps Mi (fun j => (a j).im) Hi) :
    ‖scaledStencil g (eps ^ 2) a i - 12 * lapTrace (Hr i) (Hi i)‖ ≤
      24 * (Mr + Mi) * eps ^ 2 := by
  have he : 0 < eps ^ 2 := sq_pos_of_ne_zero heps
  have h := stencil_taylor g eps Mr Mi a Hr Hi i hre him
  have hs := stencil_eq_scaled g (ne_of_gt he) a i
  rw [hs, show ((12 * eps ^ 2 : ℝ) : ℂ) = (eps ^ 2 : ℝ) * (12 : ℂ) by push_cast; ring,
    mul_assoc, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos he] at h
  apply le_of_mul_le_mul_left ?_ he
  convert h using 1
  ring

end
end C19SchrodingerPoisson
