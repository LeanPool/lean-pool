/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183BiasLong.Translate
public import LeanPool.C183ConditionedIsing.Native.C183BiasLimit.CurrentBlocks
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The original physical decomposition with its anchor origin averaged
over translations. This preserves the wordwise cut and influence controls.
It is not an averaging of Gibbs weights or a change to the marked model. -/

@[expose] public section

noncomputable section
open Finset MeasureTheory ProbabilityTheory unitInterval
namespace C183BiasLong
variable {L : ℕ} [NeZero L]

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
/-- Translate the site-indexed mark word by `g`, reading each site from its preimage. -/
def tsite (g : Site L) (a : Site L → Bool) (x : Site L) : Bool := a (x-g)

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
omit [NeZero L] in
private theorem curry_tsite (g : Site L) (a : Site L → Bool) :
    curryMarks (tsite g a)=tmark g (curryMarks a) := rfl

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
/-- Uniform average of a real-valued function over torus origins. -/
def origAvg (v : Site L → ℝ) : ℝ := ((L:ℝ)^2)⁻¹*∑ x,v x

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
/-- Average the native pressure field over translations of the marks and observation site. -/
def avgField (β J t : ℝ) {R : ℕ} (r : R ≤ L)
    (a : Site L → Bool) (x : Site L) : ℝ :=
  origAvg (fun g=>nativePressureField β J t r (tsite g a) (x+g))

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
private theorem site_count_val (c : ℝ) :
    (∑ _x : Site L,c)=(L:ℝ)^2*c := by
  simp [nsmul_eq_mul,pow_two]

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
private theorem avg_const (c : ℝ) : origAvg (fun _ : Site L=>c)=c := by
  have h : (L:ℝ)≠0 := by exact_mod_cast NeZero.ne L
  unfold origAvg
  rw [site_count_val,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ h),one_mul]

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
private theorem avg_sub (f g : Site L → ℝ) :
    origAvg (fun x=>f x-g x)=origAvg f-origAvg g := by
  unfold origAvg
  rw [sum_sub_distrib,mul_sub]

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
private theorem avg_mul (c : ℝ) (f : Site L → ℝ) :
    origAvg (fun x=>c*f x)=c*origAvg f := by
  unfold origAvg
  rw [←mul_sum]
  ring

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
private theorem avg_sum {T : Type*} [Fintype T] (f : Site L → T → ℝ) :
    origAvg (fun x=>∑ i,f x i)=∑ i,origAvg (fun x=>f x i) := by
  unfold origAvg
  rw [sum_comm,mul_sum]

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
private theorem avg_abs_bound {f : Site L → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    |origAvg f|≤C := by
  unfold origAvg
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤((L:ℝ)^2)⁻¹)]
  calc
    _≤((L:ℝ)^2)⁻¹*∑ x,|f x| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _≤((L:ℝ)^2)⁻¹*∑ _x : Site L,C :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x _=>h x) (by positivity)
    _=C := avg_const C

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
omit [NeZero L] in
private theorem update_tsite (g i : Site L) (a : Site L → Bool) (b : Bool) :
    tsite g (Function.update a i b)=Function.update (tsite g a) (i+g) b := by
  funext x
  by_cases h : x=i+g
  · subst x
    simp [tsite]
  · have h' : x-g≠i := fun e=>h (sub_eq_iff_eq_add.mp e)
    simp only [tsite,Function.update_of_ne h,Function.update_of_ne h']

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
theorem actual_averaged_wordwise_influence {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (i : Site L) (a : Site L → Bool) (x : Site L) :
    |avgField β J t r (Function.update a i true) x-
      avgField β J t r (Function.update a i false) x|≤
      torusEnvelope (screenedAmplitude β J t) (1/28) (x-i) := by
  unfold avgField
  rw [←avg_sub]
  apply avg_abs_bound
  intro g
  rw [update_tsite,update_tsite]
  have h := physical_folded_pressure_influence t0 L4 H r poly (i+g) (tsite g a) (x+g)
  rwa [show x+g-(i+g)=x-i by abel] at h

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
private theorem constant_bias_translation (p : I) (g : Site L) (F : (Site L → Bool) → ℝ) :
    gridExpectation (fun _=>p) (fun a=>F (tsite g a))=gridExpectation (fun _=>p) F := by
  let e : Site L≃Site L := Equiv.addRight g
  let E := MeasurableEquiv.piCongrLeft (fun _ : Site L => Bool) e
  have mp : MeasurePreserving E (biasedWords p (Site L)) (biasedWords p (Site L)) :=
    measurePreserving_piCongrLeft (fun _ : Site L => bernoulliMeasure true false p) e
  have same (w : Site L→Bool) : E w=tsite g w := by
    funext x
    have h := MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ : Site L => Bool) w (e.symm x)
    rw [e.apply_symm_apply] at h
    change E w x=w (x-g)
    have q : e.symm x=x-g := by
      apply e.injective
      change e (e.symm x)=(x-g)+g
      rw [e.apply_symm_apply,sub_add_cancel]
    rw [←q]
    exact h
  simpa only [←same,←actual_bias_expectation_integral] using mp.integral_comp' F

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
private theorem mean_avg (p : I) (f : (Site L → Bool) → Site L → ℝ) :
    gridExpectation (fun _=>p) (fun a=>origAvg (f a))=
      origAvg (fun x=>gridExpectation (fun _=>p) (fun a=>f a x)) := by
  unfold gridExpectation origAvg
  simp only [bitExpect_actual_product,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro a _
  ring

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
private theorem avg_mean_constant (p : I) (β J t : ℝ) {R : ℕ} (r : R ≤ L) (x : Site L) :
    gridExpectation (fun _=>p) (fun a=>avgField β J t r a x)=
      origAvg (fun y=>gridExpectation (fun _=>p) (fun a=>nativePressureField β J t r a y)) := by
  unfold avgField
  rw [mean_avg (L:=L) p (fun a g=>nativePressureField β J t r (tsite g a) (x+g))]
  unfold origAvg
  congr 1
  calc
    _=∑ g : Site L,gridExpectation (fun _=>p) (fun a=>nativePressureField β J t r a (x+g)) :=
      sum_congr rfl
        (fun g _=>constant_bias_translation p g (fun a=>nativePressureField β J t r a (x+g)))
    _=_ := Equiv.sum_comp (Equiv.addLeft x)
      (fun y=>gridExpectation (fun _=>p) (fun a=>nativePressureField β J t r a y))

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
private theorem kernel_sum_zero (q : Site L → ℂ) (hq : q 0 = 0) :
    (∑ x,(cKernel q x).re)=0 := by
  rw [←Complex.re_sum]
  have h : (∑ x,cKernel q x)=0 := by
    unfold cKernel synthesise
    rw [←mul_sum,sum_comm]
    simp_rw [←mul_sum,mode_sum]
    simp [hq]
  rw [h,Complex.zero_re]

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
private theorem avg_primitive_zero (p : I) (β J t : ℝ) {R : ℕ} (r : R ≤ L)
    (q : Site L → ℂ) (hq : q 0 = 0) (x : Site L) :
    gridExpectation (fun _=>p) (fun a=>∑ y,(cKernel q (x-y)).re*avgField β J t r a y)=0 := by
  rw [mean_convolution_exact (fun _=>p) (avgField β J t r) (fun x=>(cKernel q x).re) x]
  simp_rw [avg_mean_constant]
  rw [←sum_mul,reverse_translated_sum (fun y=>(cKernel q y).re) x,kernel_sum_zero q hq,zero_mul]

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
private theorem avg_x_zero (p : I) (β J t : ℝ) {R : ℕ} (r : R ≤ L) (x : Site L) :
    gridExpectation (fun _=>p) (fun a=>pressurePrimitiveX (avgField β J t r a) x)=0 := by
  apply avg_primitive_zero p β J t r ampX _ x
  simp [ampX,stepSymbol,chi_zero]

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
private theorem avg_y_zero (p : I) (β J t : ℝ) {R : ℕ} (r : R ≤ L) (x : Site L) :
    gridExpectation (fun _=>p) (fun a=>pressurePrimitiveY (avgField β J t r a) x)=0 := by
  apply avg_primitive_zero p β J t r ampY _ x
  simp [ampY,stepSymbol,chi_zero]

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
private theorem average_event {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊) (p : I) :
    gridEvent (fun _=>p) (fun a=>∃ x : Site L,
      originalPrimitiveThreshold β J t L < |pressurePrimitiveX (avgField β J t r a) x| ∨
      originalPrimitiveThreshold β J t L < |pressurePrimitiveY (avgField β J t r a) x|)≤
        4/(L:ℝ)^3 := by
  let w : Site L→ℝ := torusEnvelope (screenedAmplitude β J t) (1/28)
  have wpos (x) : 0<w x := mul_pos (positive_screened_amplitude β J t) (Real.exp_pos _)
  have Wpos : 0<∑ x : Site L,w x := sum_pos (fun x _=>wpos x) univ_nonempty
  have h := original_exceptional_gradient_bound (fun _=>p) (avgField β J t r) w
    (fun x=>(wpos x).le) Wpos (actual_averaged_wordwise_influence t0 L4 H r poly)
  refine (included_grid_events (p:=fun _=>p) ?_).trans h
  intro a fail
  obtain ⟨x,fx|fy⟩ := fail
  all_goals
    have lm : 0≤1+Real.log (L:ℝ) := by
      have hL : (1:ℝ)≤L := by exact_mod_cast NeZero.one_le (n:=L)
      linarith [Real.log_nonneg hL]
    have m : (∑ x : Site L,w x)≤foldedEnvelopeMass β J t :=
      torus_envelope_uniform_mass (positive_screened_amplitude β J t).le (by norm_num)
    have le : 2*(∑ x : Site L,w x)*(1+Real.log (L:ℝ))≤originalPrimitiveThreshold β J t L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m (by norm_num)) lm
  · refine ⟨(true,x),?_⟩
    change (2*(∑ x,w x))*(1+Real.log (L:ℝ))≤
      |pressurePrimitiveX (avgField β J t r a) x-
        gridExpectation (fun _=>p) (fun a=>pressurePrimitiveX (avgField β J t r a) x)|
    rw [avg_x_zero,sub_zero]
    exact le.trans fx.le
  · refine ⟨(false,x),?_⟩
    change (2*(∑ x,w x))*(1+Real.log (L:ℝ))≤
      |pressurePrimitiveY (avgField β J t r a) x-
        gridExpectation (fun _=>p) (fun a=>pressurePrimitiveY (avgField β J t r a) x)|
    rw [avg_y_zero,sub_zero]
    exact le.trans fy.le

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
omit [NeZero L] in
private theorem tside (g : Site L) (s : Site L → Bool) (x : Site L) :
    sideBit (tsite g s) (x+g)=sideBit s x := by
  simp [sideBit,tsite]

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
private theorem tfrac (g : Site L) (s : Site L → Bool) :
    phaseAreaFraction (tsite g s)=phaseAreaFraction s := by
  unfold phaseAreaFraction
  congr 1
  rw [←Equiv.sum_comp (Equiv.addRight g) (fun x=>sideBit (tsite g s) x)]
  exact sum_congr rfl (fun x _=>tside g s x)

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
private theorem tinterpolation (g : Site L) (β J t : ℝ) {R : ℕ} (r : R ≤ L) (a s : Site L → Bool) :
    nativeAreaInterpolation β J t r (tsite g a) (tsite g s)=
      nativeAreaInterpolation β J t r a s := by
  unfold nativeAreaInterpolation
  rw [tfrac,curry_tsite]
  have ht : shortPressure β J t (tmark g (curryMarks a)) (fun _ _=>true) r=
      shortPressure β J t (curryMarks a) (fun _ _=>true) r :=
    actual_short_pressure_translate g β J t (curryMarks a) (fun _ _=>true) r
  have hf : shortPressure β J t (tmark g (curryMarks a)) (fun _ _=>false) r=
      shortPressure β J t (curryMarks a) (fun _ _=>false) r :=
    actual_short_pressure_translate g β J t (curryMarks a) (fun _ _=>false) r
  rw [ht,hf]

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
private theorem tmixed (g : Site L) (β J t : ℝ) {R : ℕ} (r : R ≤ L) (a s : Site L → Bool) :
    nativeMixedPhaseDelta β J t r (tsite g a) (tsite g s)=nativeMixedPhaseDelta β J t r a s := by
  unfold nativeMixedPhaseDelta
  rw [tinterpolation,curry_tsite,curry_tsite,actual_short_pressure_translate]

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
private theorem avg_native_flux {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (a s : Site L → Bool) :
    origAvg (fun g=>nativeHomogeneousPressureDelta β J t r (tsite g a) (tsite g s))=
      ∑ x,sideBit s x*(avgField β J t r a x-(∑ y,avgField β J t r a y)/(L:ℝ)^2) := by
  have each (g : Site L) :
      nativeHomogeneousPressureDelta β J t r (tsite g a) (tsite g s)=
        ∑ x,sideBit s x*(nativePressureField β J t r (tsite g a) (x+g)-
          (∑ y,nativePressureField β J t r (tsite g a) (y+g))/(L:ℝ)^2) := by
    rw [physical_homogeneous_area_difference_is_flux t0 L4 H r poly]
    rw [←Equiv.sum_comp (Equiv.addRight g) (fun x=>sideBit (tsite g s) x*
      (nativePressureField β J t r (tsite g a) x-
        (∑ y,nativePressureField β J t r (tsite g a) y)/(L:ℝ)^2))]
    apply sum_congr rfl
    intro x _
    change sideBit (tsite g s) (x+g)*
      (nativePressureField β J t r (tsite g a) (x+g)-
        (∑ y,nativePressureField β J t r (tsite g a) y)/(L:ℝ)^2)=_
    rw [tside]
    have eq := Equiv.sum_comp (Equiv.addRight g) (nativePressureField β J t r (tsite g a))
    exact congrArg (fun W : ℝ=>sideBit s x*
      (nativePressureField β J t r (tsite g a) (x+g)-W/(L:ℝ)^2)) eq.symm
  simp_rw [each,avg_sum,avg_mul,avg_sub]
  congr 1
  funext x
  unfold avgField
  have h : origAvg (fun g=> (∑ y,nativePressureField β J t r (tsite g a) (y+g))/(L:ℝ)^2)=
      (∑ y,origAvg (fun g=>nativePressureField β J t r (tsite g a) (y+g)))/(L:ℝ)^2 := by
    simp_rw [div_eq_mul_inv,mul_comm _ (((L:ℝ)^2)⁻¹),avg_mul,avg_sum]
  rw [h]

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp C183BiasLimit in
/-- Every genuine long background is controlled on the same exceptional event.
Wordwise cut size, both homogeneous phases, and the mixed partition stay literal. -/
theorem actual_common_bias_mixed_area_exception {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊) (p : I) :
    gridEvent (fun _=>p) (fun a=>∃ s : Site L→Bool,longOnly R (curryMarks s) ∧
      nativeScreenedBoundaryCoefficient β J t L*((cutBonds (curryMarks s)).card:ℝ)<
        |nativeMixedPhaseDelta β J t r a s|)≤4/(L:ℝ)^3 := by
  refine (included_grid_events ?_).trans (average_event t0 L4 H r poly p)
  intro a fail
  obtain ⟨s,long,fail⟩ := fail
  by_contra! no
  have ox (x : Site L) : |pressurePrimitiveX (avgField β J t r a) x|≤
      originalPrimitiveThreshold β J t L := (no x).1
  have oy (x : Site L) : |pressurePrimitiveY (avgField β J t r a) x|≤
      originalPrimitiveThreshold β J t L := (no x).2
  let d := ((cutBonds (curryMarks s)).card:ℝ)
  let Δ (g : Site L) := nativeHomogeneousPressureDelta β J t r (tsite g a) (tsite g s)
  let M (g : Site L) := nativeMixedPhaseDelta β J t r (tsite g a) (tsite g s)
  have md (g : Site L) : M g=nativeMixedPhaseDelta β J t r a s := tmixed g β J t r a s
  have bd (g : Site L) : |M g-Δ g|≤nativeBoundaryBulk β J t*d := by
    have b := actual_global_mixed_pressure_physical_boundary t0 L4 H r poly
      (curryMarks (tsite g a)) (curryMarks (tsite g s)) (by
        rw [curry_tsite]
        exact actual_long_only_translate g _ long)
    have cf : ((cutBonds (curryMarks (tsite g s))).card:ℝ)=d := by
      rw [curry_tsite,actual_cut_card_translate]
    rw [cf] at b
    convert b using 2
    unfold M Δ nativeMixedPhaseDelta nativeHomogeneousPressureDelta nativeAreaInterpolation
    change _-_-(_-_)=_-selectedHomogeneousPressure β J t r (tsite g a) (tsite g s)
    ring
  have bound : |origAvg M-origAvg Δ|≤nativeBoundaryBulk β J t*d := by
    rw [←avg_sub]
    exact avg_abs_bound bd
  have cb : origAvg M=nativeMixedPhaseDelta β J t r a s := by
    rw [show M=(fun _=>nativeMixedPhaseDelta β J t r a s) from funext md]
    exact avg_const _
  have flux : |origAvg Δ|≤originalPrimitiveThreshold β J t L*d := by
    unfold Δ d
    rw [avg_native_flux t0 L4 H r poly,←gradient_cut_count_is_physical]
    exact native_area_pressure_flux _ _ _ ox oy
  have outro : |nativeMixedPhaseDelta β J t r a s|≤
      nativeScreenedBoundaryCoefficient β J t L*d := by
    rw [←cb,show origAvg M= (origAvg M-origAvg Δ)+origAvg Δ by ring]
    exact ((abs_add_le _ _).trans (add_le_add bound flux)).trans_eq (by
      unfold nativeScreenedBoundaryCoefficient
      ring)
  exact (not_lt_of_ge outro) fail

end C183BiasLong
