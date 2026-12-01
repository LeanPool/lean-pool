/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QubitLateScalar
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Scalar derivatives for the fixed controls

The radical derivative statements hold strictly above `d`.
-/

@[expose] public section

noncomputable section
namespace C149.QubitParametricDerivatives
open C149.DRE46Scalar C149.QubitLateScalar

/-- The source capacity derivative is strictly positive on the regular branch. -/
theorem mp_pos (v : ℝ) (hv : d < v) : 0 < mp v := by
  have hv0 : 0 < v := by dsimp [d] at hv; linarith
  have hR := R_pos v hv
  have hn : 0 < 2*v-d := by dsimp [d] at *; linarith
  unfold mp
  positivity

theorem capacityDerivative_pos (v : ℝ) (hv : d < v) : 0 < 1 + mp v := by
  linarith [mp_pos v hv]

theorem hasDerivAt_R (v : ℝ) (hv : d < v) :
    HasDerivAt R ((2*v-d)/(2*R v)) v := by
  have hv0 : 0 < v := by dsimp [d] at hv; linarith
  have hp : 0 < v*(v-d) := mul_pos hv0 (sub_pos.mpr hv)
  have hpoly : HasDerivAt (fun z : ℝ => z*(z-d)) (2*v-d) v := by
    convert (hasDerivAt_id v).mul ((hasDerivAt_id v).sub_const d) using 1
    · rfl
    · dsimp
      ring
  change HasDerivAt (fun z : ℝ => Real.sqrt (z*(z-d)))
    ((2*v-d)/(2*Real.sqrt (v*(v-d)))) v
  exact hpoly.sqrt (ne_of_gt hp)

theorem deriv_R (v : ℝ) (hv : d < v) :
    deriv R v = (2*v-d)/(2*R v) := (hasDerivAt_R v hv).deriv

theorem hasDerivAt_mcap (v : ℝ) (hv : d < v) :
    HasDerivAt mcap (mp v) v := by
  have hR := R_pos v hv
  change HasDerivAt (fun z : ℝ => (z+R z)/2) (mp v) v
  convert ((hasDerivAt_id v).add (hasDerivAt_R v hv)).div_const 2 using 1
  · rfl
  · unfold mp
    field_simp [ne_of_gt hR]
    ring

theorem deriv_mcap (v : ℝ) (hv : d < v) : deriv mcap v = mp v :=
  (hasDerivAt_mcap v hv).deriv

theorem hasDerivAt_C (v : ℝ) (hv : d < v) :
    HasDerivAt C (1+mp v) v := by
  exact (hasDerivAt_id v).add (hasDerivAt_mcap v hv)

theorem deriv_C (v : ℝ) (hv : d < v) : deriv C v = 1+mp v :=
  (hasDerivAt_C v hv).deriv

theorem hasDerivAt_mp (v : ℝ) (hv : d < v) :
    HasDerivAt mp (-d^2/(8*(R v)^3)) v := by
  have hR := R_pos v hv
  have hR2 := R_sq v hv.le
  have hn : HasDerivAt (fun z : ℝ => 2*z-d) 2 v := by
    simpa using ((hasDerivAt_id v).const_mul 2).sub_const d
  have hd : HasDerivAt (fun z : ℝ => 4*R z) (4*((2*v-d)/(2*R v))) v :=
    (hasDerivAt_R v hv).const_mul 4
  convert (hn.div hd (by positivity)).const_add (1/2) using 1
  · rfl
  · field_simp [ne_of_gt hR]
    dsimp [d] at hR2
    nlinarith [hR2]

theorem deriv_mp (v : ℝ) (hv : d < v) :
    deriv mp v = -d^2/(8*(R v)^3) := (hasDerivAt_mp v hv).deriv

theorem mp_deriv_neg (v : ℝ) (hv : d < v) : deriv mp v < 0 := by
  rw [deriv_mp v hv]
  have hR := R_pos v hv
  have hd : 0 < d^2 := by norm_num [d]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hd) (by positivity)

/-- Genuine derivative of the exact rational linear-angle output. -/
theorem hasDerivAt_Bmul (v : ℝ) (hv : d < v) :
    HasDerivAt (fun z : ℝ => B z*z) (9/(3+v)^2) v := by
  have hv0 : 0 < v := by dsimp [d] at hv; linarith
  have hden : 3+v ≠ 0 := by positivity
  have hdenD : HasDerivAt (fun z : ℝ => 3+z) 1 v :=
    (hasDerivAt_id v).const_add 3
  convert ((hasDerivAt_const v (3:ℝ)).div hdenD hden).mul (hasDerivAt_id v) using 1
  · rfl
  · dsimp
    field_simp [hden]
    ring

theorem hasDerivAt_Y (v : ℝ) (hv : d < v) :
    HasDerivAt Y (C149.DRE46Scalar.slope v*(1+mp v)) v := by
  have hD : 1+mp v ≠ 0 := ne_of_gt (capacityDerivative_pos v hv)
  convert (hasDerivAt_Bmul v hv).add ((hasDerivAt_mcap v hv).const_mul a) using 1
  · rfl
  · unfold C149.DRE46Scalar.slope
    field_simp [hD]

theorem deriv_Y (v : ℝ) (hv : d < v) :
    deriv Y v = C149.DRE46Scalar.slope v*(1+mp v) := (hasDerivAt_Y v hv).deriv

/-- The explicit derivative of the accepted C149.DRE46Scalar.slope function. -/
def slopeDerivative (v : ℝ) : ℝ :=
  ((-18/(3+v)^3)*(1+mp v)+(a-9/(3+v)^2)*(-d^2/(8*(R v)^3)))/(1+mp v)^2

theorem hasDerivAt_slope (v : ℝ) (hv : d < v) :
    HasDerivAt C149.DRE46Scalar.slope (slopeDerivative v) v := by
  have hv0 : 0 < v := by dsimp [d] at hv; linarith
  have hden : 3+v ≠ 0 := by positivity
  have hD : 1+mp v ≠ 0 := ne_of_gt (capacityDerivative_pos v hv)
  have hR := R_pos v hv
  have hq : HasDerivAt (fun z : ℝ => 9/(3+z)^2) (-18/(3+v)^3) v := by
    have hd := ((hasDerivAt_id v).const_add 3).pow 2
    convert (hasDerivAt_const v (9:ℝ)).div hd (pow_ne_zero 2 hden) using 1
    · rfl
    · dsimp
      field_simp [hden]
      ring
  convert (hq.add ((hasDerivAt_mp v hv).const_mul a)).div
      ((hasDerivAt_mp v hv).const_add 1) hD using 1
  · rfl
  · unfold slopeDerivative
    dsimp
    field_simp [hD,hden,ne_of_gt hR]
    ring

theorem deriv_slope (v : ℝ) (hv : d < v) :
    deriv C149.DRE46Scalar.slope v = slopeDerivative v := (hasDerivAt_slope v hv).deriv

theorem slopeDerivative_neg (v : ℝ) (hv : d < v) : slopeDerivative v < 0 := by
  have hv0 : 0 < v := by dsimp [d] at hv; linarith
  have hR := R_pos v hv
  have hD := capacityDerivative_pos v hv
  have hq : 0 < a-9/(3+v)^2 := by
    have hsq : 0 < (3+v)^2 := by positivity
    have hh : (9:ℝ)/(3+v)^2<a := by
      apply (div_lt_iff₀ hsq).2
      dsimp [a,d] at *
      nlinarith
    linarith
  have ht : -18/(3+v)^3 < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hm : -d^2/(8*(R v)^3) < 0 := by
    have hd : 0 < d^2 := by norm_num [d]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hd) (by positivity)
  unfold slopeDerivative
  exact div_neg_of_neg_of_pos
    (add_neg (mul_neg_of_neg_of_pos ht hD) (mul_neg_of_pos_of_neg hq hm)) (by positivity)

theorem slope_deriv_neg (v : ℝ) (hv : d < v) : deriv C149.DRE46Scalar.slope v < 0 := by
  rw [deriv_slope v hv]
  exact slopeDerivative_neg v hv

theorem continuousAt_slope (v : ℝ) (hv : d < v) : ContinuousAt C149.DRE46Scalar.slope v :=
  (hasDerivAt_slope v hv).continuousAt

theorem continuousAt_Y (v : ℝ) (hv : d < v) : ContinuousAt Y v :=
  (hasDerivAt_Y v hv).continuousAt

theorem continuousAt_C (v : ℝ) (hv : d < v) : ContinuousAt C v :=
  (hasDerivAt_C v hv).continuousAt

end C149.QubitParametricDerivatives
