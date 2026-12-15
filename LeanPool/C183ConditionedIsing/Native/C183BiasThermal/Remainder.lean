/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183BiasThermal.Reflection
public import LeanPool.C183ConditionedIsing.Native.C183BiasLimit.CurrentBlocks
public import LeanPool.C183ConditionedIsing.Native.C183Fair.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! C183 DRE9 fixed-bias physical empty-phase remainder. Center the *combined*
residual by reflection of the actual empty family and the existing native
zero current mean, not by assuming complement invariance or centering
individual cluster terms. All influences used below already hold wordwise. -/

@[expose] public section

noncomputable section
open Finset Filter MeasureTheory ProbabilityTheory unitInterval
namespace C183BiasThermal

variable {L : ℕ} [NeZero L]

open scoped Classical Topology in
open C183Cold C183Dipole C183Walls C183Phase C183Screened C183Gradient C183LogLaw in
open C183First C183Local C183Reach C183Fair C183BiasLimit in
private def siteReflection (c : Point L) (v : Site L) : Site L :=
  (c.1-v.1,c.2-v.2)

open scoped Classical Topology in
open C183Cold C183Dipole C183Walls C183Phase C183Screened C183Gradient C183LogLaw in
open C183First C183Local C183Reach C183Fair C183BiasLimit in
omit [NeZero L] in
private theorem site_reflection_involutive (c : Point L) :
    Function.Involutive (siteReflection c) := by
  rintro ⟨x,y⟩
  simp [siteReflection,sub_sub_cancel]

open scoped Classical Topology in
open C183Cold C183Dipole C183Walls C183Phase C183Screened C183Gradient C183LogLaw in
open C183First C183Local C183Reach C183Fair C183BiasLimit in
private theorem empty_mean_zero (p : I) (β J t : ℝ) {R : ℕ}
    (r : R ≤ L) (small : 2 * R < L) :
    C183Bias.expect p (fun a=>actualEmptyLogOdds β J t (curryMarks a) r)=0 := by
  let c : Point L := (0,0)
  let e := (site_reflection_involutive c).toPerm (siteReflection c)
  let E := MeasurableEquiv.piCongrLeft (fun _ : Site L => Bool) e
  have mp : MeasurePreserving E (biasedWords p (Site L)) (biasedWords p (Site L)) :=
    measurePreserving_piCongrLeft (fun _ : Site L => bernoulliMeasure true false p) e
  let F (a : Site L→Bool) := actualEmptyLogOdds β J t (curryMarks a) r
  have laws : (∫ w, F (E w) ∂biasedWords p (Site L)) =
      ∫ w, F w ∂biasedWords p (Site L) := mp.integral_comp' F
  have actual (w : Site L→Bool) :
      curryMarks (E w)=reflection c (curryMarks w) := by
    funext x y
    change E w (x,y) = w (siteReflection c (x,y))
    have h :=
      MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ : Site L => Bool) w (e.symm (x,y))
    rw [e.apply_symm_apply] at h
    exact h
  have odd (w : Site L→Bool) : F (E w)= -F w :=
    (congrArg (fun a=>actualEmptyLogOdds β J t a r) (actual w)).trans
      (actual_empty_log_space_odd c β J t _ r small)
  simp_rw [odd,integral_neg] at laws
  rw [actual_bias_expectation_integral]
  change (∫ w,F w ∂biasedWords p (Site L))=0
  linarith only [laws]

open scoped Classical Topology in
open C183Cold C183Dipole C183Walls C183Phase C183Screened C183Gradient C183LogLaw in
open C183First C183Local C183Reach C183Fair C183BiasLimit in
/-- The literal empty-phase log odds minus the physical vertical-domino leading term. -/
def emptyRemainder (β J t : ℝ) {R : ℕ} (r : R ≤ L) (a : Site L → Bool) : ℝ :=
  actualEmptyLogOdds β J t (curryMarks a) r-quantum β J t*verticalCurrent (curryMarks a)

open scoped Classical Topology in
open C183Cold C183Dipole C183Walls C183Phase C183Screened C183Gradient C183LogLaw in
open C183First C183Local C183Reach C183Fair C183BiasLimit in
/-- The physical residual really is centered under the same native uniform
site bias that drives the actual vertical current. -/
theorem actual_bias_empty_remainder_center (p : I) (β J t : ℝ) (L3 : 3 ≤ L)
    {R : ℕ} (r : R ≤ L) (small : 2 * R < L) :
    C183Bias.expect p (emptyRemainder β J t r)=0 := by
  let μ := biasedWords p (Site L)
  let D (a : Site L→Bool) := actualEmptyLogOdds β J t (curryMarks a) r
  let V (a : Site L→Bool) := verticalCurrent (curryMarks a)
  have int (f : (Site L→Bool)→ℝ) : Integrable f μ := by
    rw [←integrableOn_univ]
    exact IntegrableOn.of_finite Set.finite_univ
  rw [actual_bias_expectation_integral]
  change (∫ a,D a-quantum β J t*V a ∂μ)=0
  rw [integral_sub (int D) (int _),integral_const_mul,
    ←actual_bias_expectation_integral,←actual_bias_expectation_integral,
    empty_mean_zero p β J t r small,(C183Bias.exact_biased_vertical_current L3 p).1]
  ring

open scoped Classical Topology in
open C183Cold C183Dipole C183Walls C183Phase C183Screened C183Gradient C183LogLaw in
open C183First C183Local C183Reach C183Fair C183BiasLimit in
private theorem remainder_one_mark {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (R6 : 6 < R) (i : Site L) (w : Site L → Bool) :
    |emptyRemainder β J t r (Function.update w i true)-
      emptyRemainder β J t r (Function.update w i false)|≤
      nativeHighOneMarkScale β J t+foldedEnvelopeMass β J t*nativeMultiRatio β J t := by
  have low := (scalar_native_row_small_of_le (by norm_num : (0:ℝ)≤5) H).2.1
  rw [zero_sub,←neg_mul] at low
  let u := Function.update w i true
  let v := Function.update w i false
  let U := curryMarks u
  let V := curryMarks v
  have eq (x : Point L) (hi : x≠i) : U x.1 x.2=V x.1 x.2 := by
    simp [U,V,u,v,curryMarks,Function.update_of_ne hi]
  have first := actual_large_one_occurrence_one_mark H.1 t0 low r U V i eq
  let G (a : Site L→Bool) := ∑ x : Site L,nativeMultiField β J t r a x
  have multi : |G u-G v|≤foldedEnvelopeMass β J t*nativeMultiRatio β J t := by
    unfold G u v
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun x _=>actual_multi_field_folded_influence t0 L4 H r poly w i x)).trans
    rw [translated_sum]
    have amp : 0≤nativeMultiAmplitude β J t := by
      have θ : 0<nativeMultiRatio β J t := by
        unfold nativeMultiRatio quantitativeNativeRow; positivity
      exact mul_nonneg (positive_screened_amplitude β J t).le θ.le
    exact (torus_envelope_uniform_mass amp (by norm_num : (0:ℝ)<1/28)).trans_eq
      (by unfold nativeMultiAmplitude foldedEnvelopeMass; ring)
  have joined (a : Site L→Bool) :
      emptyRemainder β J t r a=actualHighOneOccurrence β J t (curryMarks a) r+G a := by
    have h := exact_actual_empty_log_remainder_first_occurrence t0 L4 H r poly a
    have f := exact_original_first_occurrence_decomposition r R6 (by omega : 3≤L) β J t a
    unfold emptyRemainder G
    linarith only [h,f]
  rw [joined,joined]
  have de : (actualHighOneOccurrence β J t U r+G u)-(actualHighOneOccurrence β J t V r+G v) =
      (actualHighOneOccurrence β J t U r-actualHighOneOccurrence β J t V r)+(G u-G v) := by ring
  rw [de]
  exact (abs_add_le _ _).trans (add_le_add first multi)

open scoped Classical Topology in
open C183Cold C183Dipole C183Walls C183Phase C183Screened C183Gradient C183LogLaw in
open C183First C183Local C183Reach C183Fair C183BiasLimit in
/-- Sum of the higher-perimeter and repeated-occurrence ratios to the critical scale. -/
def combinedCriticalRatio (β J t : ℝ) : ℝ := highCriticalRatio β J t+multiCriticalRatio β J

open scoped Classical Topology in
open C183Cold C183Dipole C183Walls C183Phase C183Screened C183Gradient C183LogLaw in
open C183First C183Local C183Reach C183Fair C183BiasLimit in
private theorem combined_pos (β J t : ℝ) : 0<combinedCriticalRatio β J t := by
  unfold combinedCriticalRatio highCriticalRatio multiCriticalRatio nativeSiteConstant
  have h : 0<1-Real.exp (-(1/28:ℝ)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  positivity

open scoped Classical Topology in
open C183Cold C183Dipole C183Walls C183Phase C183Screened C183Gradient C183LogLaw in
open C183First C183Local C183Reach C183Fair C183BiasLimit in
/-- Original fixed-bias thermal seam: actual short-empty log odds are
approximated by the physical vertical current at the native activation scale
on the same biased marks. No strict odds, long-wall, or dilute rate is inferred. -/
theorem actual_bias_empty_critical_remainder_tail (p : I) {β J t z : ℝ}
    (t0 : 0 ≤ t) (L4 : 4 ≤ L) (H : scalarNativeRowSmall β J t 5)
    {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊) (R6 : 6 < R) (small : 2 * R < L) (z0 : 0 ≤ z) :
    gridEvent (fun _ : Site L=>p) (fun a=>z*criticalNativeScale β J t L≤
      |emptyRemainder β J t r a|) ≤
        2*Real.exp (-2*z^2/(combinedCriticalRatio β J t)^2) := by
  let S := criticalNativeScale β J t L
  let C := nativeHighOneMarkScale β J t+foldedEnvelopeMass β J t*nativeMultiRatio β J t
  have lp : (0:ℝ)<L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have sp : 0<S := mul_pos lp (Real.exp_pos _)
  have de := exact_native_remainder_scales_at_critical_activation β J t L
  have ratio : (L:ℝ)*C=S*combinedCriticalRatio β J t := by
    calc
      _=nativeHighFluctuationScale β J t L+
          nativeEmptyFluctuationScale β J t L*nativeMultiRatio β J t := by
        unfold C nativeHighFluctuationScale nativeEmptyFluctuationScale
        ring
      _=_ := by rw [de.1,de.2]; unfold S combinedCriticalRatio; ring
  have cp : 0<(L:ℝ)*C := by rw [ratio]; exact mul_pos sp (combined_pos β J t)
  have cs : (∑ _i : Site L,C^2)≤((L:ℝ)*C)^2 := by
    rw [sum_const,nsmul_eq_mul]
    change (Fintype.card (Site L):ℝ)*_≤_
    rw [grid_card,Nat.cast_pow,mul_pow]
  have h := grid_binary_tail (fun _=>p) (emptyRemainder β J t r) (fun _=>C)
    (mul_nonneg z0 sp.le) (sq_pos_of_pos cp) cs
    (remainder_one_mark t0 L4 H r poly R6)
  change gridEvent (fun _ : Site L =>p) (fun a=>z*S≤
      |emptyRemainder β J t r a-C183Bias.expect p (emptyRemainder β J t r)|)≤_ at h
  rw [actual_bias_empty_remainder_center p β J t (by omega) r small,ratio] at h
  have en : -2*(z*S)^2/(S*combinedCriticalRatio β J t)^2 =
      -2*z^2/(combinedCriticalRatio β J t)^2 := by
    field_simp [sp.ne',(combined_pos β J t).ne']
  rw [en] at h
  simpa only [sub_zero,S] using h

open scoped Classical Topology in
open C183Cold C183Dipole C183Walls C183Phase C183Screened C183Gradient C183LogLaw in
open C183First C183Local C183Reach C183Fair C183BiasLimit in
/-- The actual normalized remainder tail above vanishes for each fixed
positive error threshold in the original temperature regime. -/
theorem actual_bias_empty_critical_tail_bound_vanishes {J t z : ℝ}
    (t0 : 0 ≤ t) (gap : t < J) (zp : 0 < z) :
    Tendsto (fun β : ℝ=>2*Real.exp (-2*z^2/(combinedCriticalRatio β J t)^2)) atTop (𝓝 0) := by
  have r := (true_high_critical_ratio_vanishes gap).add
    (true_multi_critical_ratio_vanishes (J:=J) (by linarith))
  have s : Tendsto (fun β : ℝ=>(combinedCriticalRatio β J t)^2) atTop (𝓝 0) := by
    simpa [combinedCriticalRatio] using r.pow 2
  have pin : Tendsto (fun β : ℝ=>((combinedCriticalRatio β J t)^2)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨s,Eventually.of_forall
        (fun β=>Set.mem_Ioi.mpr (sq_pos_of_pos (combined_pos β J t)))⟩)
  have mult : Tendsto (fun β : ℝ=>(2*z^2)*((combinedCriticalRatio β J t)^2)⁻¹)
      atTop atTop := (tendsto_const_mul_atTop_of_pos (by positivity : 0<2*z^2)).mpr pin
  have hn := (Real.tendsto_exp_neg_atTop_nhds_zero.comp mult).const_mul (2:ℝ)
  simpa [Function.comp_def,div_eq_mul_inv,neg_mul] using hn

end C183BiasThermal
