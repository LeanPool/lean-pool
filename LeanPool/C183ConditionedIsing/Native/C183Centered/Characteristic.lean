/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183Centered.CodeLaw
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Characteristic functions of the conditionally centered current. -/

@[expose] public section
namespace C183Centered
open C183Inference C183Posterior C183Dipole C183Gradient C183LocalBias
open MeasureTheory ProbabilityTheory Finset unitInterval
noncomputable section

open scoped Classical NNReal Topology in
/-- The original conditional residual variance parameter, not the total
or the observable-center variance. -/
def residualTarget (ρ ℓ : ℝ) : ℝ := ℓ^2*posteriorFraction ρ/16

open scoped Classical NNReal Topology in
/-- The centered Gaussian probability law with the target posterior residual variance. -/
def residualGaussian (ρ ℓ : ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (residualTarget ρ ℓ).toNNReal,inferInstance⟩

variable {L : ℕ} [NeZero L]

open scoped Classical NNReal Topology in
/-- An upper bound for the absolute centered contribution of row `y`. -/
def rowCap (k : ℝ) (a : Mark L) (y : ZMod L) : ℝ :=
  2*|k| * |canonicalWeight a y|

open scoped Classical NNReal Topology in
/-- Sum of the cubic and quartic row-cap errors and the posterior variance discrepancy. -/
def fiberError (p : I) (t k target : ℝ) (a : Mark L) : ℝ :=
  (∑ y,(rowCap k a y)^3) + (∑ y,(rowCap k a y)^4) +
    |k^2*posteriorVariance p t a-target|

open scoped Classical NNReal Topology in
theorem row_cap_nonneg (k : ℝ) (a : Mark L) (y : ZMod L) : 0≤rowCap k a y := by
  unfold rowCap
  positivity

open scoped Classical NNReal Topology in
theorem fiber_error_nonneg (p : I) (t k target : ℝ) (a : Mark L) :
    0≤fiberError p t k target a := by
  unfold fiberError
  exact add_nonneg (add_nonneg (sum_nonneg fun y _=>pow_nonneg (row_cap_nonneg k a y) _)
    (sum_nonneg fun y _=>pow_nonneg (row_cap_nonneg k a y) _)) (abs_nonneg _)

open scoped Classical NNReal Topology in
theorem native_cap_scale (k : ℝ) (a : Mark L) (y : ZMod L) : rowCap k a y≤(L:ℝ)*|k| := by
  unfold rowCap
  rw [canonical_weight_abs]
  have h := mul_le_mul_of_nonneg_left (native_row_abs a y) (show 0≤2*|k| by positivity)
  exact h.trans_eq (by ring)

open scoped Classical NNReal Topology in
private theorem bound_atom (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) (k : ℝ)
    (a : Mark L) (y : ZMod L) (d : Bool) :
    |rowResidual p k a y d| ≤ rowCap k a y := by
  rw [rowCap,canonical_weight_abs]
  exact residual_abs_bound p hp hq k a y d

open scoped Classical NNReal Topology in
private theorem finite_as_int {G : Type*} [NormedAddCommGroup G]
    (μ : Measure Bool) [IsFiniteMeasure μ] (f : Bool → G) : Integrable f μ := by
  rw [←integrableOn_univ]
  exact IntegrableOn.of_finite Set.finite_univ

open scoped Classical NNReal Topology in
private def atomCF (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) (k : ℝ)
    (a : Mark L) (y : ZMod L) (u : ℝ) : ℂ :=
  charFun ((orientLaw p hp hq a y).map (rowResidual p k a y)) u

open scoped Classical NNReal Topology in
private theorem atom_cf_norm (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) (k : ℝ)
    (a : Mark L) (y : ZMod L) (u : ℝ) : ‖atomCF p hp hq k a y u‖≤1 := by
  have hprob : IsProbabilityMeasure ((orientLaw p hp hq a y).map (rowResidual p k a y)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).2 inferInstance
  exact @norm_charFun_le_one ℝ _ _ _ _ hprob u

open scoped Classical NNReal Topology in
private theorem variance_upper (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) (k : ℝ)
    (a : Mark L) (y : ZMod L) : rowVariance p hp hq k a y≤(rowCap k a y)^2 := by
  unfold rowVariance
  have h : ∀ d : Bool,(rowResidual p k a y d)^2≤(rowCap k a y)^2 := by
    intro d
    have H := bound_atom p hp hq k a y d
    rw [←sq_abs (rowResidual p k a y d)]
    exact pow_le_pow_left₀ (abs_nonneg _) H 2
  exact (integral_mono (finite_as_int _ _) (integrable_const _) h).trans_eq (by simp)

open scoped Classical NNReal Topology in
private def C3 (K u : ℝ) := |u|^3*Real.exp (|u| * K)
open scoped Classical NNReal Topology in
private def C4 (K u : ℝ) := (u^2/2)^2*Real.exp (u^2*K^2/2)
open scoped Classical NNReal Topology in
/-- The combined prefactor in the characteristic-function error bound at frequency `u`. -/
def cfConstant (K u : ℝ) :=
  |u|^3*Real.exp (|u| * K) + (u^2/2)^2*Real.exp (u^2*K^2/2) + u^2/2

open scoped Classical NNReal Topology in
private theorem atom_cf_quadratic (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) (k u K : ℝ)
    (a : Mark L) (y : ZMod L) (bK : rowCap k a y ≤ K) :
    ‖atomCF p hp hq k a y u-(1-((u^2*rowVariance p hp hq k a y/2:ℝ):ℂ))‖ ≤
      C3 K u*(rowCap k a y)^3 := by
  let v := rowVariance p hp hq k a y
  let R := rowCap k a y
  let X := rowResidual p k a y
  let μ := orientLaw p hp hq a y
  let z (d : Bool) : ℂ := ((u*X d:ℝ):ℂ)*Complex.I
  let A (d : Bool) : ℂ := 1+z d-((u^2*(X d)^2/2:ℝ):ℂ)
  have r0 : 0≤R := row_cap_nonneg k a y
  have hnorm (d : Bool) : ‖z d‖=|u| * |X d| := by simp [z,Real.norm_eq_abs]
  have he (d : Bool) : ‖Complex.exp (z d)-A d‖≤C3 K u*R^3 := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (z d) 3
    have zsq : (z d)^2=-((u^2*(X d)^2:ℝ):ℂ) := by
      unfold z
      rw [mul_pow,Complex.I_sq,mul_neg,mul_one,←Complex.ofReal_pow]
      norm_cast
      ring
    have heq : (∑ m ∈ range 3,(z d)^m/(m.factorial:ℂ))=A d := by
      norm_num [sum_range_succ,A,zsq]
      ring
    rw [heq,hnorm] at h
    have hd : |X d|≤R := bound_atom p hp hq k a y d
    apply h.trans
    unfold C3
    calc
      _ ≤ (|u| * R)^3*Real.exp (|u| * K) := by
        apply mul_le_mul
        · exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) 3
        · exact Real.exp_monotone (mul_le_mul_of_nonneg_left (hd.trans bK) (abs_nonneg _))
        · positivity
        · positivity
      _ = _ := by ring
  have hcf : atomCF p hp hq k a y u= ∫ d,Complex.exp (z d) ∂μ := by
    rw [atomCF,charFun_apply_real,integral_map (measurable_of_finite X).aemeasurable (by fun_prop)]
    simp only [z,X,μ,Complex.ofReal_mul]
  have hmean : (∫ d,X d ∂μ)=0 := row_residual_center p hp hq k a y
  have hvar : (∫ d,(X d)^2 ∂μ)=v := rfl
  have hA : (∫ d,A d ∂μ)=1-((u^2*v/2:ℝ):ℂ) := by
    have qe (d : Bool) : A d=1+(u:ℂ)*Complex.I*(X d:ℂ)-
        ((u:ℂ)^2/2)*((X d)^2:ℝ) := by
      unfold A z
      push_cast
      ring
    simp_rw [qe]
    rw [integral_sub (finite_as_int _ _) (finite_as_int _ _),
      integral_add (finite_as_int _ _) (finite_as_int _ _),
      integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul,
      integral_complex_ofReal,integral_complex_ofReal,hmean,hvar]
    push_cast
    ring
  change ‖atomCF p hp hq k a y u-(1-((u^2*v/2:ℝ):ℂ))‖≤C3 K u*R^3
  rw [hcf,←hA,←integral_sub (finite_as_int _ _) (finite_as_int _ _)]
  apply (norm_integral_le_integral_norm _).trans
  exact (integral_mono (finite_as_int _ _) (integrable_const _) he).trans_eq
    (by rw [integral_const,probReal_univ,one_smul])

open scoped Classical NNReal Topology in
private theorem exp_quad_remainder (s : ℝ) (hs : 0 ≤ s) :
    ‖(Real.exp (-s):ℂ)-(1-(s:ℂ))‖≤s^2*Real.exp s := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (-(s:ℂ)) 2
  convert h using 1
  · congr 1
    norm_num [sum_range_succ]
    ring
  · simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]

open scoped Classical NNReal Topology in
private theorem atom_cf_gaussian (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) (k u K : ℝ)
    (a : Mark L) (y : ZMod L) (bK : rowCap k a y ≤ K) :
    ‖atomCF p hp hq k a y u-
        (Real.exp (-(u^2*rowVariance p hp hq k a y/2)):ℂ)‖≤
      C3 K u*(rowCap k a y)^3 + C4 K u*(rowCap k a y)^4 := by
  let R := rowCap k a y
  let v := rowVariance p hp hq k a y
  let s := u^2*v/2
  have h0 : 0≤v := row_variance_nonneg p hp hq k a y
  have r0 : 0≤R := row_cap_nonneg k a y
  have k0 : 0≤K := r0.trans bK
  have hR := variance_upper p hp hq k a y
  have s0 : 0≤s := by unfold s; positivity
  have be : s≤u^2*K^2/2 := by
    unfold s
    have b := hR.trans (pow_le_pow_left₀ r0 bK 2)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b (sq_nonneg _)) (by norm_num)
  have q1 : s^2 ≤ (u^2/2)^2*R^4 := by
    calc
      _ ≤ (u^2*R^2/2)^2 := pow_le_pow_left₀ s0
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR (sq_nonneg _)) (by norm_num)) 2
      _ = _ := by ring
  have br : ‖(Real.exp (-s):ℂ)-(1-(s:ℂ))‖≤C4 K u*R^4 := by
    apply (exp_quad_remainder s s0).trans
    calc
      _ ≤ ((u^2/2)^2*R^4)*Real.exp (u^2*K^2/2) :=
        mul_le_mul q1 (Real.exp_monotone be) (Real.exp_pos _).le (by positivity)
      _ = _ := by unfold C4;ring
  have h := atom_cf_quadratic p hp hq k u K a y bK
  change ‖atomCF p hp hq k a y u-(Real.exp (-s):ℂ)‖≤_
  calc
    _ ≤ ‖atomCF p hp hq k a y u-(1-(s:ℂ))‖+
        ‖(1-(s:ℂ))-(Real.exp (-s):ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by rw [norm_sub_rev (1-(s:ℂ))]; exact add_le_add h br

open scoped Classical NNReal Topology in
private theorem real_gaussian_atomic_norm (u v : ℝ) (hv : 0 ≤ v) :
    ‖(Real.exp (-(u^2*v/2)):ℂ)‖≤1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le,←Real.exp_zero]
  apply Real.exp_monotone
  linarith [show 0≤u^2*v/2 by positivity]

open scoped Classical NNReal Topology in
private theorem product_diff_le_sum {α : Type*} (s : Finset α) (f g : α → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) :
    ‖(∏ i∈s,f i)-(∏ i∈s,g i)‖≤∑ i∈s,‖f i-g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s ihs ih =>
    have p1 : ‖∏ j∈s,f j‖≤1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _=>norm_nonneg _) (fun j _=>hf j)
    rw [prod_insert ihs,prod_insert ihs,sum_insert ihs]
    have e : f i*(∏ j∈s,f j)-g i*(∏ j∈s,g j)=
        (f i-g i)*(∏ j∈s,f j)+g i*((∏ j∈s,f j)-(∏ j∈s,g j)) := by ring
    rw [e]
    apply (norm_add_le _ _).trans
    simp only [norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) p1)
      ((mul_le_of_le_one_left (norm_nonneg _) (hg i)).trans ih)

open scoped Classical NNReal Topology in
private theorem residual_cf_product (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) (k u : ℝ)
    (a : Mark L) : charFun (residualLaw p hp hq k a : Measure ℝ) u =
      ∏ y,atomCF p hp hq k a y u := by
  let X (y : ZMod L) (d : Code L) := rowResidual p k a y (d y)
  let μ := codeLaw p hp hq a
  have h := independent_residual_rows p hp hq k a
  have e := congrFun (h.charFun_map_fun_sum_eq_prod
      (fun y=>(measurable_of_finite (X y)).aemeasurable)) u
  change charFun (μ.map (fun d=>∑ y,X y d)) u=_
  rw [e,Finset.prod_apply]
  apply prod_congr rfl
  intro y _
  rw [charFun_apply_real,integral_map (measurable_of_finite (X y)).aemeasurable (by fun_prop)]
  unfold atomCF
  rw [charFun_apply_real,integral_map (measurable_of_finite _).aemeasurable (by fun_prop)]
  exact code_eval_integral p hp hq a y
    (fun d=>Complex.exp ((u:ℂ)*(rowResidual p k a y d:ℂ)*Complex.I))

open scoped Classical NNReal Topology in
private theorem exp_drop_bound {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) :
    |Real.exp (-x)-Real.exp (-y)|≤|x-y| := by
  wlog h : x≤y with w
  · simpa only [abs_sub_comm] using w y0 x0 (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_monotone (neg_le_neg h))),
    abs_of_nonpos (sub_nonpos.mpr h)]
  have e : Real.exp (-x)-Real.exp (-y)=Real.exp (-x)*(1-Real.exp (-(y-x))) := by
    rw [mul_sub,mul_one,←Real.exp_add]
    congr
    ring
  rw [e]
  have q : 1-Real.exp (-(y-x))≤y-x := by linarith [Real.add_one_le_exp (-(y-x))]
  have r : Real.exp (-x)≤1 := by rw [←Real.exp_zero];exact Real.exp_monotone (neg_nonpos.mpr x0)
  exact (mul_le_mul_of_nonneg_left q (Real.exp_pos _).le).trans
    ((mul_le_of_le_one_left (sub_nonneg.mpr h) r).trans_eq (by ring))

open scoped Classical NNReal Topology in
/-- Native quantitative characteristic-function bound for every frequency,
using one common scalar error attached to the actual posterior fiber. -/
theorem actual_residual_cf_bound (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) {t : ℝ} (ht : 0 < t)
    (k K u target : ℝ) (tar : 0 ≤ target) (a : Mark L)
    (bK : ∀ y, rowCap k a y ≤ K) :
    ‖charFun (residualLaw p hp hq k a : Measure ℝ) u-
        charFun (gaussianReal 0 target.toNNReal) u‖≤cfConstant K u*fiberError p t k target a := by
  let R (y : ZMod L) := rowCap k a y
  let v (y : ZMod L) := rowVariance p hp hq k a y
  let s := k^2*posteriorVariance p t a
  let f (y : ZMod L) := atomCF p hp hq k a y u
  let g (y : ZMod L) := (Real.exp (-(u^2*v y/2)):ℂ)
  have b0 : 0≤s := by
    unfold s
    rw [←scaled_variance_sum p hp hq ht]
    exact sum_nonneg fun y _=>row_variance_nonneg p hp hq k a y
  have eq : (∏ y,g y)=(Real.exp (-(u^2*s/2)):ℂ) := by
    unfold g
    simp_rw [←Complex.ofReal_prod,←Real.exp_sum]
    congr 2
    have e (y : ZMod L) : -(u^2*v y/2)=(-(u^2/2))*v y := by ring
    simp_rw [e,←mul_sum]
    rw [show (∑ y,v y)=s from scaled_variance_sum p hp hq ht k a]
    ring
  have ga : charFun (gaussianReal 0 target.toNNReal) u= (Real.exp (-(u^2*target/2)):ℂ) := by
    rw [charFun_gaussianReal,Complex.ofReal_exp]
    congr 1
    have T : (target.toNNReal:ℂ)=(target:ℂ) := by
      exact_mod_cast Real.coe_toNNReal target tar
    rw [T]
    push_cast
    ring
  rw [residual_cf_product,ga]
  change ‖(∏ y,f y)-(Real.exp (-(u^2*target/2)):ℂ)‖≤_
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∏ y,g y) _).trans
  have e1 : ‖(∏ y,f y)-(∏ y,g y)‖ ≤
      C3 K u*(∑ y,(R y)^3)+C4 K u*(∑ y,(R y)^4) := by
    apply (product_diff_le_sum univ f g (fun y=>atom_cf_norm p hp hq k a y u)
      (fun y=>real_gaussian_atomic_norm u _ (row_variance_nonneg p hp hq k a y))).trans
    rw [mul_sum,mul_sum,←sum_add_distrib]
    exact sum_le_sum fun y _=>atom_cf_gaussian p hp hq k u K a y (bK y)
  have e2 : ‖(∏ y,g y)-(Real.exp (-(u^2*target/2)):ℂ)‖≤(u^2/2)*|s-target| := by
    rw [eq,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have h := exp_drop_bound (x:=u^2*s/2) (y:=u^2*target/2)
      (by positivity) (by positivity)
    simpa only [show u^2*s/2-u^2*target/2=(u^2/2)*(s-target) by ring,abs_mul,
      abs_of_nonneg (show 0≤u^2/2 by positivity)] using h
  apply (add_le_add e1 e2).trans
  unfold cfConstant fiberError
  change _≤(C3 K u+C4 K u+u^2/2)*((∑ y,(R y)^3)+(∑ y,(R y)^4)+|s-target|)
  have h3 : 0≤∑ y,(R y)^3 := sum_nonneg fun y _=>pow_nonneg (row_cap_nonneg k a y) _
  have h4 : 0≤∑ y,(R y)^4 := sum_nonneg fun y _=>pow_nonneg (row_cap_nonneg k a y) _
  have c3 : 0≤C3 K u := by unfold C3;positivity
  have c4 : 0≤C4 K u := by unfold C4;positivity
  have b : 0≤|s-target| := abs_nonneg _
  have u0 : 0≤u^2/2 := by positivity
  nlinarith only [mul_nonneg c3 h4,mul_nonneg c3 b,mul_nonneg c4 h3,mul_nonneg c4 b,
    mul_nonneg u0 h3,mul_nonneg u0 h4]

end
end C183Centered
