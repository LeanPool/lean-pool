/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under MIT license as described in the upstream LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.PreparedRingChart
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! # IdealPolar for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open MeasureTheory


/-- Exact polar-coordinate conversion of a radially weighted planar Fourier
kernel. The radial weight is not assumed to be a delta ring, and the angular
phase retains both transverse site coordinates. This is the ideal comparison
integral; identifying it with the prepared torus integral is a separate step. -/
theorem ideal_radial_plane_polar (w : ℝ → ℝ) (m n : ℝ) :
    (∫ p : ℝ × ℝ,
      (w (p.1 ^ 2 + p.2 ^ 2) : ℂ) * C19Airy.phase (m * p.1 + n * p.2)) =
    ∫ p in polarCoord.target,
      p.1 • ((w (p.1 ^ 2) : ℂ) *
        C19Airy.phase (p.1 * (m * Real.cos p.2 + n * Real.sin p.2))) := by
  rw [← integral_comp_polarCoord_symm]
  apply setIntegral_congr_fun polarCoord.open_target.measurableSet
  intro p _
  have hcoord : polarCoord.symm p =
      (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := rfl
  dsimp only
  rw [hcoord]
  simp only [Prod.fst, Prod.snd]
  have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq p.2]
  rw [hsq]
  congr 2
  ring

end C19Bessel
