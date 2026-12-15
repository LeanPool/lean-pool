/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitCapacityInverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Convex.Deriv

/-! Actual derivatives of the printed general qubit scalar controls. -/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
open C149.OnePlaneScalar C149.ScalarSupportMax
variable (P : C149.GeneralQubitScalar.Params)

/-- The square-root term `√(z (z - d))` in the larger mass branch. -/
def rad (z : ℝ) : ℝ := Real.sqrt (z*(z-P.d))
/-- The derivative formula for the larger mass branch `m` above `d`. -/
def mp (z : ℝ) : ℝ := 1/2+(2*z-P.d)/(4*P.rad z)
/-- The second derivative formula for the larger mass branch `m` above `d`. -/
def mpp (z : ℝ) : ℝ := -P.d^2/(8*(P.rad z)^3)
/-- The derivative of `w(z) = z B(z)` on nonnegative angles, equal to `B(z)²`. -/
def wp (z : ℝ) : ℝ := P.B z^2
/-- The second derivative formula for the weighted overlap `w` on nonnegative angles. -/
def wpp (z : ℝ) : ℝ := -2*P.a^2*P.c^2/(P.a+P.c^2*z)^3
/-- The derivative formula for the input capacity `Cap` above `d`. -/
def cp (z : ℝ) : ℝ := P.alpha+(P.beta-P.alpha)*P.mp z
/-- The second derivative formula for the input capacity `Cap` above `d`. -/
def cpp (z : ℝ) : ℝ := (P.beta-P.alpha)*P.mpp z
/-- The derivative formula for the output `Y` above `d`. -/
def yp (z : ℝ) : ℝ := P.alpha*P.wp z+(P.beta-P.alpha)*P.a*P.mp z
/-- The profile slope along the parametric curve, given by output rate over capacity rate. -/
def slope (z : ℝ) : ℝ := P.yp z/P.cp z
/-- The derivative formula for the profile slope with respect to the angle above `d`. -/
def slopep (z : ℝ) : ℝ :=
  (P.alpha*P.wpp z*P.cp z+P.alpha*(P.a-P.wp z)*P.cpp z)/(P.cp z)^2

lemma rad_pos (z : ℝ) (hz : P.d < z) : 0<P.rad z :=
  Real.sqrt_pos.2 (mul_pos (lt_trans P.d_pos hz) (sub_pos.mpr hz))
lemma rad_sq (z : ℝ) (hz : P.d ≤ z) : P.rad z^2=z*(z-P.d) :=
  Real.sq_sqrt (mul_nonneg (le_trans P.d_pos.le hz) (sub_nonneg.mpr hz))
lemma mp_pos (z : ℝ) (hz : P.d < z) : 0<P.mp z := by
  have hR := P.rad_pos z hz
  have hn : 0<2*z-P.d := by linarith [P.d_pos]
  unfold mp; positivity
lemma cp_pos (z : ℝ) (hz : P.d < z) : 0<P.cp z := by
  have hm := P.mp_pos z hz
  have hg := sub_nonneg.mpr P.hab
  unfold cp; exact add_pos_of_pos_of_nonneg P.ha (mul_nonneg hg hm.le)
lemma mpp_neg (z : ℝ) (hz : P.d < z) : P.mpp z<0 := by
  have hR := P.rad_pos z hz
  unfold mpp
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos P.d_pos)) (by positivity)
lemma wpp_neg (hc : 0 < P.c) (z : ℝ) (hz : 0 ≤ z) : P.wpp z<0 := by
  have ha := P.a_pos
  have hd := P.den_pos z hz
  unfold wpp
  exact div_neg_of_neg_of_pos (by nlinarith [mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hc)])
    (by positivity)

lemma hasStrictDerivAt_rad (z : ℝ) (hz : P.d < z) :
    HasStrictDerivAt P.rad ((2*z-P.d)/(2*P.rad z)) z := by
  have hp : 0<z*(z-P.d) := mul_pos (lt_trans P.d_pos hz) (sub_pos.mpr hz)
  have hd : HasStrictDerivAt (fun u : ℝ => u*(u-P.d)) (2*z-P.d) z := by
    convert (hasStrictDerivAt_id z).mul ((hasStrictDerivAt_id z).sub_const P.d) using 1
    · rfl
    · dsimp; ring
  exact hd.sqrt (ne_of_gt hp)
lemma hasStrictDerivAt_m (z : ℝ) (hz : P.d < z) :
    HasStrictDerivAt P.m (P.mp z) z := by
  have hR := P.rad_pos z hz
  have hm : P.m=(fun u : ℝ => (u+P.rad u)/2) := funext P.m_formula
  rw [hm]
  convert ((hasStrictDerivAt_id z).add (P.hasStrictDerivAt_rad z hz)).div_const 2 using 1
  · rfl
  · dsimp only [mp]; ring
lemma hasStrictDerivAt_Cap (z : ℝ) (hz : P.d < z) :
    HasStrictDerivAt P.Cap (P.cp z) z := by
  convert ((hasStrictDerivAt_id z).const_mul P.alpha).add
    ((P.hasStrictDerivAt_m z hz).const_mul (P.beta-P.alpha)) using 1
  · rfl
  · dsimp only [cp]; ring
lemma hasDerivAt_mp (z : ℝ) (hz : P.d < z) : HasDerivAt P.mp (P.mpp z) z := by
  have hR := P.rad_pos z hz
  have hR2 := P.rad_sq z hz.le
  have hn : HasDerivAt (fun u : ℝ => 2*u-P.d) 2 z := by
    simpa using ((hasDerivAt_id z).const_mul 2).sub_const P.d
  have hd := (P.hasStrictDerivAt_rad z hz).hasDerivAt.const_mul 4
  convert (hn.div hd (by positivity)).const_add (1/2) using 1
  · rfl
  · dsimp only [mpp]
    field_simp [ne_of_gt hR]
    nlinarith [hR2]
lemma hasDerivAt_cp (z : ℝ) (hz : P.d < z) : HasDerivAt P.cp (P.cpp z) z :=
  ((P.hasDerivAt_mp z hz).const_mul (P.beta-P.alpha)).const_add P.alpha
lemma hasDerivAt_w (z : ℝ) (hz : 0 ≤ z) : HasDerivAt P.w (P.wp z) z := by
  have hd := P.den_pos z hz
  have hD : HasDerivAt (fun u : ℝ => P.a+P.c^2*u) (P.c^2) z :=
    by convert ((hasDerivAt_id z).const_mul (P.c^2)).const_add P.a using 1 <;> simp
  convert ((hasDerivAt_const z P.a).div hD (ne_of_gt hd)).mul (hasDerivAt_id z) using 1
  · funext u; change u*(P.a/(P.a+P.c^2*u))=(P.a/(P.a+P.c^2*u))*u; ring
  · dsimp only [Pi.div_apply,Pi.mul_apply,id_eq]
    change (P.a/(P.a+P.c^2*z))^2=_
    field_simp [ne_of_gt hd]
    ring
lemma hasDerivAt_L (z : ℝ) (hz : 0 ≤ z) : HasDerivAt P.L (P.wp z-P.a) z :=
  by
    convert (P.hasDerivAt_w z hz).sub ((hasDerivAt_id z).const_mul P.a) using 1
    · rfl
    · simp
lemma hasDerivAt_wp (z : ℝ) (hz : 0 ≤ z) : HasDerivAt P.wp (P.wpp z) z := by
  have hd := P.den_pos z hz
  have hD : HasDerivAt (fun u : ℝ => P.a+P.c^2*u) (P.c^2) z :=
    by convert ((hasDerivAt_id z).const_mul (P.c^2)).const_add P.a using 1 <;> simp
  convert ((hasDerivAt_const z P.a).div hD (ne_of_gt hd)).pow 2 using 1
  · rfl
  · dsimp only [wpp,Pi.div_apply,Pi.mul_apply,id_eq]
    norm_num only
    field_simp [ne_of_gt hd]
    ring
lemma hasDerivAt_Y (z : ℝ) (hz : P.d < z) : HasDerivAt P.Y (P.yp z) z := by
  have h := ((P.hasDerivAt_w z (le_of_lt (lt_trans P.d_pos hz))).const_mul P.alpha).add
    ((P.hasStrictDerivAt_m z hz).hasDerivAt.const_mul ((P.beta-P.alpha)*P.a))
  convert h using 1
  · funext u
    dsimp [Y,outputValue,w,B,a,m]
    ring
  · rfl
lemma yp_eq_slope_mul (z : ℝ) (hz : P.d < z) : P.yp z=P.slope z*P.cp z := by
  unfold slope; field_simp [ne_of_gt (P.cp_pos z hz)]
lemma slope_eq (z : ℝ) (hz : P.d < z) :
    P.slope z=P.a+P.alpha*(P.wp z-P.a)/P.cp z := by
  unfold slope
  field_simp [ne_of_gt (P.cp_pos z hz)]
  dsimp only [yp,cp]
  ring
lemma hasDerivAt_slope (z : ℝ) (hz : P.d < z) : HasDerivAt P.slope (P.slopep z) z := by
  have h := (((P.hasDerivAt_wp z (le_of_lt (lt_trans P.d_pos hz))).const_mul P.alpha).add
      ((P.hasDerivAt_mp z hz).const_mul ((P.beta-P.alpha)*P.a))).div
    (P.hasDerivAt_cp z hz) (ne_of_gt (P.cp_pos z hz))
  convert h using 1
  · rfl
  · dsimp only [slopep,Pi.add_apply,Pi.div_apply,Pi.mul_apply,id_eq]
    field_simp [ne_of_gt (P.cp_pos z hz)]
    dsimp only [cp,cpp,yp]
    ring
lemma wp_lt_a (hc : 0 < P.c) (z : ℝ) (hz : P.t < z) : P.wp z<P.a := by
  have hz0 := lt_trans P.t_pos hz
  have hd := P.den_pos z hz0.le
  have hs : Real.sqrt P.a<P.a+P.c^2*z := by
    rw [←P.den_t]
    nlinarith [mul_pos (sq_pos_of_pos hc) (sub_pos.mpr hz)]
  have hprod : P.a<(P.a+P.c^2*z)^2 := by nlinarith [P.sqrt_a_sq,P.sqrt_a_pos]
  unfold wp
  rw [P.B_formula,div_pow]
  apply (div_lt_iff₀ (sq_pos_of_pos hd)).2
  nlinarith [mul_lt_mul_of_pos_left hprod P.a_pos]
lemma slope_bounds (hc : 0 < P.c) (z : ℝ) (hz : P.zs < z) :
    0<P.slope z ∧ P.slope z<P.a := by
  have hzd := lt_of_le_of_lt P.zs_mem.1 hz
  have hm := P.mp_pos z hzd
  have hb := P.B_pos z (le_of_lt (lt_trans P.d_pos hzd))
  have hwp := P.wp_lt_a hc z (lt_of_le_of_lt P.t_le_zs hz)
  have hg := sub_nonneg.mpr P.hab
  constructor
  · unfold slope yp
    exact div_pos (add_pos_of_pos_of_nonneg (mul_pos P.ha (sq_pos_of_pos hb))
      (mul_nonneg (mul_nonneg hg P.a_pos.le) hm.le))
      (P.cp_pos z hzd)
  · rw [P.slope_eq z hzd]
    have h : P.alpha*(P.wp z-P.a)/P.cp z<0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg P.ha (sub_neg.mpr hwp)) (P.cp_pos z hzd)
    linarith
lemma slopep_neg (hc : 0 < P.c) (z : ℝ) (hz : P.zs < z) : P.slopep z<0 := by
  have hzd := lt_of_le_of_lt P.zs_mem.1 hz
  have hwp := P.wp_lt_a hc z (lt_of_le_of_lt P.t_le_zs hz)
  have hcpp : P.cpp z≤0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr P.hab) (P.mpp_neg
    z hzd).le
  unfold slopep
  exact div_neg_of_neg_of_pos
    (add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg P.ha
      (P.wpp_neg hc z (le_of_lt (lt_trans P.d_pos hzd)))) (P.cp_pos z hzd))
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg P.ha.le (sub_nonneg.mpr hwp.le)) hcpp))
    (sq_pos_of_pos (P.cp_pos z hzd))

end C149.GeneralQubitScalar.Params
