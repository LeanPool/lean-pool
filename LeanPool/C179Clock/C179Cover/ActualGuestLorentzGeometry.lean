/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.NativeGuestRowOrbit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual Guest Lorentz Geometry. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane Set A62U5.Deck
open scoped MatrixGroups UpperHalfPlane
noncomputable section

private theorem geometry_lorentz_dot (x y : CoverVector) :
    dotProduct (guestCovector x) y = lorentzPair x y := by
  rw [guest_covector_literal, Matrix.vec3_dotProduct]
  change x 0 * y 0 + (-x 1) * y 1 + (-x 2) * y 2 =
    x 0 * y 0 - x 1 * y 1 - x 2 * y 2
  ring

private theorem geometry_lorentz_symm (x y : CoverVector) :
    lorentzPair x y = lorentzPair y x := by
  unfold lorentzPair
  ring

private theorem geometry_lorentz_smul_left (r : ℝ) (x y : CoverVector) :
    lorentzPair (r • x) y = r * lorentzPair x y := by
  simp only [lorentzPair, Pi.smul_apply, smul_eq_mul]
  ring

private theorem geometry_lorentz_smul_right (r : ℝ) (x y : CoverVector) :
    lorentzPair x (r • y) = r * lorentzPair x y := by
  rw [geometry_lorentz_symm x (r • y), geometry_lorentz_smul_left,
    geometry_lorentz_symm y x]

theorem actual_guest_lorentz_invariant
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (h0 : 0 ≤ D) (v : ℍ) (g : Λ)
    (x y : CoverVector) :
    lorentzPair ((actualDeckMatrix (g : PGL(2, ℝ))).mulVec x)
      ((actualDeckMatrix (g : PGL(2, ℝ))).mulVec y) = lorentzPair x y := by
  let M := actualDeckMatrix (g : PGL(2, ℝ))
  let P (w : CoverVector) : CoverVector →ₗ[ℝ] ℝ :=
    dotProductEquiv ℝ (Fin 3) (guestCovector w)
  have hP (w z : CoverVector) : P w z = lorentzPair w z := geometry_lorentz_dot w z
  have hSpan := original_guest_future_orbit_span Λ hD h0 v
  have extend (w : CoverVector)
      (hw : ∀ b : Λ, lorentzPair (M.mulVec w) (M.mulVec (futurePort (b • v))) =
        lorentzPair w (futurePort (b • v))) (z : CoverVector) :
      lorentzPair (M.mulVec w) (M.mulVec z) = lorentzPair w z := by
    let K := (P (M.mulVec w)).comp M.mulVecLin
    have he : K = P w := by
      apply LinearMap.ext_on hSpan
      rintro _ ⟨b, rfl⟩
      change P (M.mulVec w) (M.mulVec (futurePort (b • v))) = P w (futurePort (b • v))
      simpa only [hP] using hw b
    have hz := DFunLike.congr_fun he z
    change P (M.mulVec w) (M.mulVec z) = P w z at hz
    simpa only [hP] using hz
  have horbit (a b : Λ) :
      lorentzPair (M.mulVec (futurePort (a • v))) (M.mulVec (futurePort (b • v))) =
        lorentzPair (futurePort (a • v)) (futurePort (b • v)) := by
    change lorentzPair ((actualDeckMatrix (g : PGL(2, ℝ))).mulVec (futurePort (a • v)))
      ((actualDeckMatrix (g : PGL(2, ℝ))).mulVec (futurePort (b • v))) = _
    simp only [actual_deck_intertwines]
    change lorentzPair (futurePort (g • (a • v))) (futurePort (g • (b • v))) = _
    rw [actual_port_pair_cosh, actual_port_pair_cosh, subgroup_dist Λ g]
  refine extend x ?_ y
  intro a
  rw [geometry_lorentz_symm (M.mulVec x) _, geometry_lorentz_symm x _]
  exact extend (futurePort (a • v)) (horbit a) x

private theorem lorentz_cleared_continuous (w : CoverVector) :
    Continuous (fun z : ℂ => lorentzPair w (clearedPort z.re z.im)) := by
  let Q : ℂ → ℝ := fun z => z.re ^ 2 + z.im ^ 2
  have hQ : Continuous Q := (Complex.continuous_re.pow 2).add (Complex.continuous_im.pow 2)
  change Continuous (fun z : ℂ =>
    w 0 * (Q z + 1) - w 1 * (2 * z.re) - w 2 * (Q z - 1))
  exact ((continuous_const.mul (hQ.add continuous_const)).sub
    (continuous_const.mul (continuous_const.mul Complex.continuous_re))).sub
      (continuous_const.mul (hQ.sub continuous_const))

theorem actual_guest_bounded_lorentz_pairing_zero
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (h0 : 0 ≤ D) (v : ℍ)
    (w : CoverVector) (C : ℝ)
    (hBound : ∀ g : Λ, |lorentzPair w (futurePort (g • v))| ≤ C) :
    w = 0 := by
  let S : Set ℂ := {z | |lorentzPair w (clearedPort z.re z.im)| ≤ (2 * z.im) * C}
  have hS : IsClosed S := isClosed_le (lorentz_cleared_continuous w).abs
    ((continuous_const.mul Complex.continuous_im).mul continuous_const)
  have hmem : Set.range (fun g : Λ => ((g • v : ℍ) : ℂ)) ⊆ S := by
    rintro _ ⟨g, rfl⟩
    change |lorentzPair w (clearedPort (g • v).re (g • v).im)| ≤ (2 * (g • v).im) * C
    have hp : 0 ≤ 2 * (g • v).im := mul_nonneg (by norm_num) (g • v).im_pos.le
    rw [actual_cleared_port_scale, geometry_lorentz_smul_right, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (hBound g) hp
  have hBoundary (a : ℝ) : lorentzPair w (clearedPort a 0) = 0 := by
    have he := (closure_minimal hmem hS)
      (original_guest_orbit_real_axis_closure Λ hD h0 v a)
    have hle : |lorentzPair w (clearedPort a 0)| ≤ 0 := by
      change |lorentzPair w (clearedPort ((a : ℂ).re) ((a : ℂ).im))| ≤
        (2 * (a : ℂ).im) * C at he
      simpa only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul] using he
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  have ha := hBoundary (-1)
  have hb := hBoundary 0
  have hc := hBoundary 1
  norm_num [lorentzPair, clearedPort, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail] at ha hb hc
  funext i
  fin_cases i
  · change w 0 = 0
    linarith only [ha,hc]
  · change w 1 = 0
    linarith only [ha,hc]
  · change w 2 = 0
    linarith only [ha,hb,hc]

theorem actual_guest_invariant_line_is_null
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (h0 : 0 ≤ D) (v : ℍ)
    (w : CoverVector) (hw : w ≠ 0)
    (hLine : ∀ g : Λ, ∃ r : ℝ, (actualDeckMatrix (g : PGL(2, ℝ))).mulVec w = r • w) :
    lorentzPair w w = 0 := by
  by_contra hn
  apply hw
  refine actual_guest_bounded_lorentz_pairing_zero Λ hD h0 v w
    (|lorentzPair w (futurePort v)|) ?_
  intro g
  obtain ⟨r, hr⟩ := hLine g⁻¹
  have hww := actual_guest_lorentz_invariant Λ hD h0 v g⁻¹ w w
  rw [hr] at hww
  have hSquare : r ^ 2 * lorentzPair w w = lorentzPair w w := by
    calc
      _ = lorentzPair (r • w) (r • w) := by
        rw [geometry_lorentz_smul_left, geometry_lorentz_smul_right]
        ring
      _ = _ := hww
  have hrSq : r ^ 2 = 1 := (mul_left_inj' hn).mp (hSquare.trans (one_mul _).symm)
  have hAbs : |r| = 1 := by
    rcases sq_eq_one_iff.mp hrSq with h | h
    · rw [h, abs_one]
    · rw [h, abs_neg, abs_one]
  have hv : (actualDeckMatrix ((g⁻¹ : Λ) : PGL(2, ℝ))).mulVec (futurePort (g • v)) =
      futurePort v := by
    rw [actual_deck_intertwines]
    change futurePort (g⁻¹ • (g • v)) = futurePort v
    rw [inv_smul_smul]
  have hEq := actual_guest_lorentz_invariant Λ hD h0 v g⁻¹ w (futurePort (g • v))
  rw [hr, hv, geometry_lorentz_smul_left] at hEq
  rw [← hEq, abs_mul, hAbs, one_mul]

end
end C179Cover
