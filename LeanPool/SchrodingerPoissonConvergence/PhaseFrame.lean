/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.InfiniteStep

/-! # Carrier phase on successive native layers -/

@[expose] public section

namespace C19SchrodingerPoisson

open LeanDirac C19Core.CoarseGraining Complex

noncomputable section
variable {Site : Type}

/-- Sitewise multiplication of a profile by a single complex number. -/
def phaseScale (z : ℂ) (p : Profile Site) : Profile Site := fun i => z * p i

theorem area_phase_covariant (g : C19Lattice Site) (z : ℂ) (p c : Profile Site) (i : Site) :
    stencil g (fun j => c j * phaseScale z p j) i =
      z * stencil g (fun j => c j * p j) i := by
  have h : (fun j => c j * phaseScale z p j) = fun j => z * (c j * p j) := by
    funext j
    unfold phaseScale
    ring
  rw [h, stencil_scale]

theorem psi_phase_covariant (g : C19Lattice Site) (z : ℂ) (p c : Profile Site)
    (hz : normSq z = 1) (i : Site) :
    psiForce g (phaseScale z p) c i = z * psiForce g p c i := by
  rw [psiForce_explicit, psiForce_explicit, area_phase_covariant]
  simp only [phaseScale, normSq_mul, hz, one_mul]
  ring

theorem chi_phase_invariant (g : C19Lattice Site) (z : ℂ) (p c : Profile Site)
    (hz : normSq z = 1) (i : Site) :
    chiForce g (phaseScale z p) c i = chiForce g p c i := by
  rw [chiForce_explicit, chiForce_explicit, area_phase_covariant]
  have hu : star z * z = 1 := by
    rw [mul_comm, Complex.star_def, mul_conj, hz, ofReal_one]
  simp only [phaseScale, normSq_mul, hz, one_mul, star_mul]
  rw [show star (p i) * star z * (z * stencil g (fun j => c j * p j) i) =
      star (p i) * (star z * z) * stencil g (fun j => c j * p j) i by ring, hu, mul_one]

/-- The matter carrier can be compared in the phase frame of any middle
layer. The exact regulator update is unaffected by this phase change. -/
theorem infinite_carrier_covariance (h : ℝ) (z : ℂ) (hz : normSq z = 1)
    (pOld cOld p c : Profile Stage1Native.SharedAction.CubicSite) :
    LeanEinstein.Stage1.InfiniteDynamics.next h
        (infiniteState (phaseScale z pOld) cOld) (infiniteState (phaseScale z p) c) =
      infiniteState
        (phaseScale z
          (fun i => scalarCenteredStep h (pOld i) (p i) (psiForce infiniteC19 p c i)))
        (fun i => scalarCenteredStep h (cOld i) (c i) (chiForce infiniteC19 p c i)) := by
  rw [infinite_native_step]
  apply congrArg₂ infiniteState
  · funext i
    rw [psi_phase_covariant _ _ _ _ hz]
    unfold scalarCenteredStep phaseScale
    ring
  · funext i
    rw [chi_phase_invariant _ _ _ _ hz]

end
end C19SchrodingerPoisson
