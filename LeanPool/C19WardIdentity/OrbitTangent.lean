/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WardIdentity.PhaseCurve

/-! C19 Ward identity: OrbitTangent results. -/

@[expose] public section

namespace C19Ward

open LeanDirac C19Core.CoarseGraining Complex

noncomputable section

variable {Site : Type}

/-- At zero phase the matter-field real coordinate moves initially by minus
its imaginary coordinate. This is the native `I * Psi` generator. -/
theorem matter_orbit_real_tangent (q : VectorLayer Site)
    (i : Site) (j : Fin 3) :
    HasDerivAt
      (fun t : ℝ => ((rotatePsi (unitPhase t) (q i)).1 j).re)
      (-((q i).1 j).im) 0 := by
  have hc := (Real.hasDerivAt_cos 0).mul_const ((q i).1 j).re
  have hs := (Real.hasDerivAt_sin 0).mul_const ((q i).1 j).im
  have h := hc.sub hs
  convert h using 1
  · ext t
    simp [rotatePsi, unitPhase, Complex.mul_re, smul_eq_mul]
  · simp

/-- The imaginary coordinate moves initially by the real coordinate. -/
theorem matter_orbit_imag_tangent (q : VectorLayer Site)
    (i : Site) (j : Fin 3) :
    HasDerivAt
      (fun t : ℝ => ((rotatePsi (unitPhase t) (q i)).1 j).im)
      ((q i).1 j).re 0 := by
  have hs := (Real.hasDerivAt_sin 0).mul_const ((q i).1 j).re
  have hc := (Real.hasDerivAt_cos 0).mul_const ((q i).1 j).im
  have h := hs.add hc
  convert h using 1
  · ext t
    simp [rotatePsi, unitPhase, Complex.mul_im, smul_eq_mul]
    ring
  · simp

/-- The chi-field phase orbit has the same imaginary generator on its own
native coordinate, independently of the matter-field phase. -/
theorem chi_orbit_real_tangent (q : VectorLayer Site)
    (i : Site) (j : Fin 3) :
    HasDerivAt
      (fun t : ℝ => ((rotateChi (unitPhase t) (q i)).2 j).re)
      (-((q i).2 j).im) 0 := by
  have hc := (Real.hasDerivAt_cos 0).mul_const ((q i).2 j).re
  have hs := (Real.hasDerivAt_sin 0).mul_const ((q i).2 j).im
  have h := hc.sub hs
  convert h using 1
  · ext t
    simp [rotateChi, unitPhase, Complex.mul_re, smul_eq_mul]
  · simp

theorem chi_orbit_imag_tangent (q : VectorLayer Site)
    (i : Site) (j : Fin 3) :
    HasDerivAt
      (fun t : ℝ => ((rotateChi (unitPhase t) (q i)).2 j).im)
      ((q i).2 j).re 0 := by
  have hs := (Real.hasDerivAt_sin 0).mul_const ((q i).2 j).re
  have hc := (Real.hasDerivAt_cos 0).mul_const ((q i).2 j).im
  have h := hs.add hc
  convert h using 1
  · ext t
    simp [rotateChi, unitPhase, Complex.mul_im, smul_eq_mul]
    ring
  · simp

end
end C19Ward
