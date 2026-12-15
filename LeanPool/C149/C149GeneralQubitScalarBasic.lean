/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QubitPhysicalProfileLower
public import LeanPool.C149.C149.ScalarSupportMax
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! General printed qubit scalar controls. All value functions below are aliases
of the accepted literal fixed-z value and compact angle maximum. -/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar
open C149.OnePlaneScalar C149.ScalarSupportMax
open C149.DRE44.QubitPhysicalProfileLower C149.DRE44.QubitFaithfulExactLower

/-- The two trace-one helper eigenvalues, preparation overlap, and ordered rate caps with their
admissibility conditions. -/
structure Params where
  /-- The larger helper eigenvalue, allowing equality with `q`. -/
  p : ℝ
  /-- The smaller helper eigenvalue, allowing equality with `p`. -/
  q : ℝ
  /-- The real overlap of the two pure preparation columns. -/
  c : ℝ
  /-- The positive preparation exponent that caps the label-one rates. -/
  alpha : ℝ
  /-- The preparation exponent that caps the label-zero rates, with `alpha ≤ beta`. -/
  beta : ℝ
  hp : 0 < p
  hq : 0 < q
  hqp : q ≤ p
  hpq : p + q = 1
  hc : 0 ≤ c
  hc1 : c < 1
  ha : 0 < alpha
  hab : alpha ≤ beta

namespace Params
variable (P : Params)
/-- The baseline transmitted fraction `1 - c^2` at overlap `c`. -/
def a : ℝ := aValue P.c
/-- The lower endpoint `4 * p * q` of the admissible scalar angle interval. -/
def d : ℝ := 4*P.p*P.q
/-- The transmitted fraction `a / (a + c^2 * z)` at scalar angle `z`. -/
def B (z : ℝ) : ℝ := bValue P.c z
/-- The transmitted mass `z * B z` at scalar angle `z`. -/
def w (z : ℝ) : ℝ := z*P.B z
/-- The excess transmitted mass at angle `z` above the baseline `a * z`. -/
def L (z : ℝ) : ℝ := P.w z-P.a*z
/-- The larger mass root `(z + Real.sqrt (z * (z - d))) / 2` at scalar angle `z`. -/
def m (z : ℝ) : ℝ := mPlus P.p P.q z
/-- The full input cost `alpha * z + (beta - alpha) * m z` at angle `z`. -/
def Cap (z : ℝ) : ℝ := capacity P.p P.q P.alpha P.beta z
/-- The scalar output at angle `z` when the input reaches its full cost `Cap z`. -/
def Y (z : ℝ) : ℝ := outputValue P.p P.q P.c P.alpha P.beta z
/-- The angle `sqrt a / (1 + sqrt a)` at which the slope of `w` equals `a`. -/
def t : ℝ := Real.sqrt P.a/(1+Real.sqrt P.a)
/-- The switch angle given by the larger of the lower endpoint `d` and the slope-matching angle
`t`. -/
def zs : ℝ := max P.d P.t
/-- The scalar output at fixed angle `z` and input budget `xi`, with both rate layers capped. -/
def G (z xi : ℝ) : ℝ := fixedZValue P.p P.q P.c P.alpha P.beta z xi
/-- The larger of the product output and the maximum over the admissible angles at budget `xi`. -/
def H (xi : ℝ) : ℝ := max (P.a*min xi P.beta)
  (angleMaximum P.p P.q P.c P.alpha P.beta xi)
/-- The explicit inverse of `Cap` on the image of the admissible angle interval `[d, 1]`. -/
def capInv (xi : ℝ) : ℝ :=
  let D := (P.alpha+P.beta)*xi-(P.beta-P.alpha)^2*P.d/4
  2*xi^2/(D+Real.sqrt (D^2-4*P.alpha*P.beta*xi^2))

lemma a_pos : 0<P.a := by
  have hc2 : P.c^2<1 := by nlinarith [P.hc,P.hc1]
  dsimp [a,aValue]; linarith
lemma a_le_one : P.a≤1 := by dsimp [a,aValue]; nlinarith [sq_nonneg P.c]
lemma d_pos : 0<P.d := by dsimp [d]; exact mul_pos (mul_pos (by norm_num) P.hp) P.hq
lemma d_le_one : P.d≤1 := by dsimp [d]; nlinarith [sq_nonneg (P.p-P.q),P.hpq]
lemma beta_pos : 0<P.beta := lt_of_lt_of_le P.ha P.hab
lemma den_pos (z : ℝ) (hz : 0 ≤ z) : 0<P.a+P.c^2*z :=
  add_pos_of_pos_of_nonneg P.a_pos (mul_nonneg (sq_nonneg _) hz)
lemma B_pos (z : ℝ) (hz : 0 ≤ z) : 0<P.B z :=
  div_pos P.a_pos (P.den_pos z hz)
lemma B_formula (z : ℝ) : P.B z=P.a/(P.a+P.c^2*z) := rfl
lemma B_one : P.B 1=P.a := by
  exact bValue_one P.c P.hc1 P.hc
lemma B_antitone : AntitoneOn P.B (Set.Ici 0) := by
  intro x hx y hy hxy
  exact div_le_div_of_nonneg_left P.a_pos.le (P.den_pos x hx)
    (by nlinarith [mul_nonneg (sq_nonneg P.c) (sub_nonneg.mpr hxy)])
lemma a_le_B (z : ℝ) (hz : z ∈ Set.Icc 0 1) : P.a≤P.B z := by
  rw [←P.B_one]
  exact P.B_antitone hz.1 (by norm_num) hz.2
lemma w_diff (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    P.w y-P.w x=P.a^2*(y-x)/((P.a+P.c^2*x)*(P.a+P.c^2*y)) := by
  unfold w
  rw [P.B_formula,P.B_formula]
  have hdx : P.a+x*P.c^2≠0 := by nlinarith [P.den_pos x hx]
  have hdy : P.a+y*P.c^2≠0 := by nlinarith [P.den_pos y hy]
  field_simp [ne_of_gt (P.den_pos x hx),ne_of_gt (P.den_pos y hy),hdx,hdy]
  ring
lemma w_strictMono : StrictMonoOn P.w (Set.Ici 0) := by
  intro x hx y hy hxy
  have h := P.w_diff x y hx hy
  have ha := P.a_pos
  have hd := mul_pos (P.den_pos x hx) (P.den_pos y hy)
  have hn : 0<P.a^2*(y-x)/((P.a+P.c^2*x)*(P.a+P.c^2*y)) := by positivity
  linarith
lemma L_nonneg (z : ℝ) (hz : z ∈ Set.Icc 0 1) : 0≤P.L z := by
  have h := mul_nonneg hz.1 (sub_nonneg.mpr (P.a_le_B z hz))
  dsimp [L,w]; nlinarith
lemma Y_eq (z : ℝ) : P.Y z=P.a*P.Cap z+P.alpha*P.L z := by
  unfold Y Cap L w outputValue capacity B a
  ring
lemma m_formula (z : ℝ) : P.m z=(z+Real.sqrt (z*(z-P.d)))/2 := by
  unfold m mPlus d
  congr 3
lemma m_strictMono : StrictMonoOn P.m (Set.Ici P.d) := by
  intro x hx y hy hxy
  change P.d≤x at hx
  change P.d≤y at hy
  have hpoly : x*(x-P.d)≤y*(y-P.d) := by
    have hp := mul_nonneg (sub_nonneg.mpr hxy.le)
      (show 0≤y+x-P.d by linarith [P.d_pos])
    nlinarith
  have hs := Real.sqrt_le_sqrt hpoly
  rw [P.m_formula,P.m_formula]
  linarith
lemma Cap_strictMono : StrictMonoOn P.Cap (Set.Ici P.d) := by
  intro x hx y hy hxy
  have hm := (P.m_strictMono hx hy hxy).le
  have hmul := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr P.hab)
  have hal : P.alpha*x<P.alpha*y := mul_lt_mul_of_pos_left hxy P.ha
  change P.alpha*x+(P.beta-P.alpha)*P.m x<
    P.alpha*y+(P.beta-P.alpha)*P.m y
  linarith
lemma Y_mono : MonotoneOn P.Y (Set.Ici P.d) := by
  intro x hx y hy hxy
  have hx0 : 0≤x := le_trans P.d_pos.le hx
  have hy0 : 0≤y := le_trans P.d_pos.le hy
  have hw := P.w_strictMono.monotoneOn hx0 hy0 hxy
  have hm := P.m_strictMono.monotoneOn hx hy hxy
  have h1 := mul_le_mul_of_nonneg_left hw P.ha.le
  have h2 := mul_le_mul_of_nonneg_left hm
    (mul_nonneg (sub_nonneg.mpr P.hab) P.a_pos.le)
  change P.alpha*x*P.B x+(P.beta-P.alpha)*P.a*P.m x≤
    P.alpha*y*P.B y+(P.beta-P.alpha)*P.a*P.m y
  dsimp [w] at h1
  nlinarith
lemma Cap_ge (z : ℝ) (hz : P.d ≤ z) : P.alpha*z≤P.Cap z := by
  have hz0 : 0≤z := le_trans P.d_pos.le hz
  have hm : 0≤P.m z := by rw [P.m_formula]; positivity
  change P.alpha*z≤P.alpha*z+(P.beta-P.alpha)*P.m z
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr P.hab) hm)
lemma Cap_one : P.Cap 1=P.alpha*P.q+P.beta*P.p := by
  have hm := mPlus_one P.p P.q P.hp P.hq P.hqp P.hpq
  unfold Cap capacity
  rw [hm]
  linear_combination -P.alpha*P.hpq
lemma Cap_one_le_beta : P.Cap 1≤P.beta := by
  rw [P.Cap_one]
  have h := mul_nonneg (sub_nonneg.mpr P.hab) P.hq.le
  nlinarith [congrArg (fun x : ℝ => P.beta*x) P.hpq]
lemma L_one : P.L 1=0 := by simp [L,w,P.B_one]
lemma Y_one : P.Y 1=P.a*P.Cap 1 := by rw [P.Y_eq,P.L_one]; ring
lemma Cap_continuous : Continuous P.Cap := by
  unfold Cap capacity mPlus
  fun_prop
lemma exists_capacity (xi : ℝ) (hxi : xi ∈ Set.Icc (P.Cap P.d) (P.Cap 1)) :
    ∃ z∈Set.Icc P.d 1, P.Cap z=xi := by
  exact intermediate_value_Icc P.d_le_one P.Cap_continuous.continuousOn hxi

end Params
end C149.GeneralQubitScalar
