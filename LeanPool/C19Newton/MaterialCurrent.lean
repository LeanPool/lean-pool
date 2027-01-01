/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.LatticeDiracDerivation.Core.ExteriorArea
public import LeanPool.LatticeDiracDerivation.Core.C19Geometry
public import LeanPool.LatticeDiracDerivation.Gauge.MatterPhase

/-! # MaterialCurrent -/

@[expose] public section

noncomputable section

namespace LeanNewton

open BigOperators
open LeanDirac

/-!
# Native material-current algebra

This file records the directed C19 current readout of the native area field
`W = chi wedge psi`.  It is an observable derived from the two v40.5 fields;
it is not a third field and it is not a force law.  The antisymmetry theorem is
the finite-bond identity needed before a continuity or center-of-charge proof.
-/

variable {Site : Type}

/-- The exterior area field formed from the two native fields at one site. -/
def areaField (state : LeanDirac.State Site) (i : Site) : LeanDirac.C3 :=
  LeanDirac.wedge (state.chi i) (state.psi i)

/-- The signed native material current, twice the directed action flux. -/
def nativeBondCurrent (edge : LeanDirac.Bond Site)
    (state : LeanDirac.State Site) : ℝ :=
  2 * LeanGauge.Matter.flux state edge

theorem nativeBondCurrent_eq_inner (edge : LeanDirac.Bond Site)
    (state : LeanDirac.State Site) :
    nativeBondCurrent edge state =
      -(2 * edge.weight / LeanDirac.chi0 ^ 2) *
        (LeanDirac.inner (areaField state edge.source)
          (areaField state edge.target)).im := by
  simp only [nativeBondCurrent, LeanGauge.Matter.flux, LeanGauge.Matter.cross, LeanGauge.area,
    LeanDirac.inner, areaField, LeanDirac.chi0, Complex.im_sum]
  ring

theorem inner_swap_conj (u v : LeanDirac.C3) :
    LeanDirac.inner v u = star (LeanDirac.inner u v) := by
  apply Complex.ext <;>
    simp [LeanDirac.inner, Complex.mul_re, Complex.mul_im,
      Fin.sum_univ_succ] <;> ring

theorem nativeBondCurrent_reverse
    (state : LeanDirac.State Site)
    (edge : LeanDirac.Bond Site)
    (reverse : LeanDirac.Bond Site)
    (hsource : reverse.source = edge.target)
    (htarget : reverse.target = edge.source)
    (hweight : reverse.weight = edge.weight) :
    nativeBondCurrent reverse state = -nativeBondCurrent edge state := by
  simp only [nativeBondCurrent_eq_inner]
  rw [hsource, htarget, hweight]
  rw [inner_swap_conj]
  simp only [Complex.star_def, Complex.conj_im]
  ring

theorem nativeBondCurrent_zero_of_real_multiple
    (state : LeanDirac.State Site)
    (edge : LeanDirac.Bond Site)
    (r : ℝ)
    (hmultiple : areaField state edge.target =
      fun component => (r : ℂ) * areaField state edge.source component) :
    nativeBondCurrent edge state = 0 := by
  simp only [nativeBondCurrent_eq_inner]
  have hinner : LeanDirac.inner (areaField state edge.source)
      (areaField state edge.target) =
      (r : ℂ) * LeanDirac.density (areaField state edge.source) := by
    unfold LeanDirac.inner LeanDirac.density
    rw [hmultiple]
    apply Complex.ext <;>
      simp [Complex.normSq, Complex.mul_re, Complex.mul_im,
        Fin.sum_univ_succ] <;> ring
  rw [hinner]
  simp

theorem nativeBondCurrent_zero_of_equal_area
    (state : LeanDirac.State Site)
    (edge : LeanDirac.Bond Site)
    (hequal : areaField state edge.target = areaField state edge.source) :
    nativeBondCurrent edge state = 0 := by
  apply nativeBondCurrent_zero_of_real_multiple state edge 1
  simpa using hequal

end LeanNewton
end
