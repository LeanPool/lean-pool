/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.Bounds

/-! # The joint local consistency certificate -/

@[expose] public section

namespace C19SchrodingerPoisson

open LeanDirac C19Core.CoarseGraining Complex
noncomputable section

variable {Site : Type}

/-- The real and imaginary parts of a sampled profile have their own Hessians
and fourth-order spatial remainder bounds. -/
structure SpatialSample (g : C19Lattice Site) (eps : ℝ) (A : Profile Site) where
  /-- Hessian samples for the real part of the comparison envelope. -/
  realHessian : Site → Hessian
  /-- Hessian samples for the imaginary part of the comparison envelope. -/
  imagHessian : Site → Hessian
  /-- Uniform directional Taylor remainder bound for the real envelope component. -/
  realError : ℝ
  /-- Uniform directional Taylor remainder bound for the imaginary envelope component. -/
  imagError : ℝ
  reTaylor : SpatialTaylor g eps realError (fun j => (A j).re) realHessian
  imTaylor : SpatialTaylor g eps imagError (fun j => (A j).im) imagHessian

/-- Complex Laplacian obtained by tracing the two sampled Hessians. -/
def SpatialSample.lap {g : C19Lattice Site} {eps : ℝ} {A : Profile Site}
    (s : SpatialSample g eps A) (i : Site) : ℂ :=
  lapTrace (s.realHessian i) (s.imagHessian i)

/-- Aggregate C19 stencil error from the two component remainders. -/
def SpatialSample.error {g : C19Lattice Site} {eps : ℝ} {A : Profile Site}
    (s : SpatialSample g eps A) : ℝ :=
  24 * (s.realError + s.imagError)

theorem SpatialSample.scaled_bound {g : C19Lattice Site} {eps : ℝ} {A : Profile Site}
    (s : SpatialSample g eps A) (heps : eps ≠ 0) (i : Site) :
    ‖scaledStencil g (eps ^ 2) A i - 12 * s.lap i‖ ≤ s.error * eps ^ 2 :=
  scaled_stencil_taylor g heps s.realError s.imagError A
    s.realHessian s.imagHessian i s.reTaylor s.imTaylor

/-- In the same trial step the matter and regulator position defects are
bounded jointly. The factor h squared times e squared is the units of the
first retained forces. The remaining right sides expose the spatial scale,
the exact carrier correction and the higher native force terms. -/
theorem joint_residual_bounds (g : C19Lattice Site) (h : ℝ) {eps : ℝ} (heps : eps ≠ 0)
    (stable : 0 ≤ centeredPhaseRateSq h 361)
    (prev A next : Profile Site) (oldV V newV : Site → ℝ)
    (sA : SpatialSample g eps A) (sV : SpatialSample g eps (fun j => (V j : ℂ)))
    (i : Site) (B Em Ep C : ℂ)
    (hprev : prev i = A i - (h : ℂ) * (eps ^ 2 : ℝ) * B + ((h : ℂ) * (eps ^ 2 : ℝ)) ^ 2 * Em)
    (hnext : next i = A i + (h : ℂ) * (eps ^ 2 : ℝ) * B + ((h : ℂ) * (eps ^ 2 : ℝ)) ^ 2 * Ep)
    (ht : (newV i : ℂ) - 2 * V i + oldV i = ((h : ℂ) * (eps ^ 2 : ℝ)) ^ 2 * C)
    (hSch : matterEquation (A i) B (sA.lap i) (V i))
    (hPoi : regulatorEquation (A i) (sV.lap i)) :
    let e := eps ^ 2
    let K := scaledStencil g e A i
    let P := scaledStencil g e (fun j => V j * A j) i
    ‖psiDefect g h e (carrierStep h) prev A next V i‖ ≤ h ^ 2 * e ^ 2 *
      ((6859 / 2 : ℝ) * h ^ 2 * ‖B‖ +
        e * (sA.error + ‖Ep‖ + ‖Em‖ + ‖psiTail e (V i) (A i) K P‖)) ∧
    ‖chiDefect g h e A oldV V newV i‖ ≤ h ^ 2 * e ^ 2 *
      (e * (sV.error + ‖C‖ + ‖chiTail e (V i) (A i) K P‖)) := by
  let e := eps ^ 2
  let K := scaledStencil g e A i
  let P := scaledStencil g e (fun j => V j * A j) i
  let U := scaledStencil g e (fun j => (V j : ℂ)) i
  have he : 0 ≤ e := sq_nonneg eps
  have hn : e ≠ 0 := pow_ne_zero 2 heps
  have hK := stencil_eq_scaled g hn A i
  have hP := stencil_eq_scaled g hn (fun j => (V j : ℂ) * A j) i
  have hU := stencil_eq_scaled g hn (fun j => (V j : ℂ)) i
  change stencil g A i = (e : ℂ) * K at hK
  change stencil g (fun j => (V j : ℂ) * A j) i = (e : ℂ) * P at hP
  change stencil g (fun j => (V j : ℂ)) i = (e : ℂ) * U at hU
  have hm := norm_psi_defect g he (carrier_exact h stable) prev A next V i B Em Ep K P
    (sA.lap i) hprev hnext hK hP hSch
  have hc := norm_chi_defect g (h := h) he A oldV V newV i C K P U
    (sV.lap i) ht hK hP hU hPoi
  have hF := carrier_frequency_error h stable
  have hA : ‖K - 12 * sA.lap i‖ ≤ sA.error * e := sA.scaled_bound heps i
  have hV : ‖U - 12 * sV.lap i‖ ≤ sV.error * e := sV.scaled_bound heps i
  have hfactors : 0 ≤ h ^ 2 * e ^ 2 := by positivity
  refine ⟨hm.trans (mul_le_mul_of_nonneg_left ?_ hfactors),
    hc.trans (mul_le_mul_of_nonneg_left ?_ hfactors)⟩
  · have hd := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hF (show 0 ≤ (2 : ℝ) by norm_num))
      (norm_nonneg B)
    linarith only [hd, hA]
  · linarith only [hV]

end
end C19SchrodingerPoisson
