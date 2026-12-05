/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183RareStrict.Bound
public import LeanPool.C183ConditionedIsing.Native.C183BiasStrict.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The checked new native dilute remainder and actual cubic mass error
vanish on the original domino quantum. -/

@[expose] public section

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory unitInterval
namespace C183RareStrict

open scoped Classical in
open C183Bias C183BiasLimit C183BiasStrict C183BiasThermal C183Gradient C183Screened in
open C183Cold C183Dipole C183Local C183First C183LogLaw C183Fair C183Phase in
private def foldFactor : ℝ := (2/(1-Real.exp (-(1/28:ℝ))))^2

open scoped Classical in
open C183Bias C183BiasLimit C183BiasStrict C183BiasThermal C183Gradient C183Screened in
open C183Cold C183Dipole C183Local C183First C183LogLaw C183Fair C183Phase in
private theorem foldFactor_pos : 0<foldFactor := by
  have t : Real.exp (-(1/28:ℝ))<1 := by rw [←Real.exp_zero,Real.exp_lt_exp]; norm_num
  exact sq_pos_of_pos (div_pos (by norm_num) (sub_pos.mpr t))

open scoped Classical in
open C183Bias C183BiasLimit C183BiasStrict C183BiasThermal C183Gradient C183Screened in
open C183Cold C183Dipole C183Local C183First C183LogLaw C183Fair C183Phase in
private def tailFactor (β J t : ℝ) : ℝ :=
  4*rollConstant^2*(Real.exp 9*highCriticalRatio β J t+multiCriticalRatio β J/foldFactor)

open scoped Classical in
open C183Bias C183BiasLimit C183BiasStrict C183BiasThermal C183Gradient C183Screened in
open C183Cold C183Dipole C183Local C183First C183LogLaw C183Fair C183Phase in
private theorem amplitude_critical (β J t : ℝ) (L : ℕ) :
    nativeDiluteAmplitude β J t L=(L:ℝ)*Real.exp (-β*criticalActivation J t)*tailFactor β J t := by
  let e := Real.exp (-β*criticalActivation J t)
  have high : highSiteScale β J t=e*(Real.exp 9*highCriticalRatio β J t) := by
    have h : nativeHighOneMarkScale β J t=e*highCriticalRatio β J t := by
      simpa only [nativeHighFluctuationScale,criticalNativeScale,Nat.cast_one,one_mul,e]
        using (exact_native_remainder_scales_at_critical_activation β J t 1).1
    have eq : highSiteScale β J t=Real.exp 9*nativeHighOneMarkScale β J t := by
      unfold highSiteScale nativeHighOneMarkScale
      ring
    rw [eq,h]
    ring
  have multi : nativeMultiAmplitude β J t=e*(multiCriticalRatio β J/foldFactor) := by
    have h : (screenedAmplitude β J t*foldFactor)*nativeMultiRatio β J t=
        e*multiCriticalRatio β J := by
      simpa only [nativeEmptyFluctuationScale,criticalNativeScale,foldedEnvelopeMass,foldFactor,
        Nat.cast_one,one_mul,e] using
          (exact_native_remainder_scales_at_critical_activation β J t 1).2
    have h' : nativeMultiAmplitude β J t*foldFactor=e*multiCriticalRatio β J := by
      unfold nativeMultiAmplitude
      calc
        _=(screenedAmplitude β J t*foldFactor)*nativeMultiRatio β J t := by ring
        _=_ := h
    calc
      _=(e*multiCriticalRatio β J)/foldFactor := (eq_div_iff foldFactor_pos.ne').2 h'
      _=_ := by ring
  unfold nativeDiluteAmplitude exactLocalScale tailFactor
  rw [high,multi]
  change _=(L:ℝ)*e*_
  ring

open scoped Classical in
open C183Bias C183BiasLimit C183BiasStrict C183BiasThermal C183Gradient C183Screened in
open C183Cold C183Dipole C183Local C183First C183LogLaw C183Fair C183Phase in
/-- The side-one dilute error amplitude divided by the native domino coefficient. -/
def rareQuantumFactor (β J t : ℝ) : ℝ := nativeDiluteAmplitude β J t 1/quantum β J t

open scoped Classical in
open C183Bias C183BiasLimit C183BiasStrict C183BiasThermal C183Gradient C183Screened in
open C183Cold C183Dipole C183Local C183First C183LogLaw C183Fair C183Phase in
theorem actual_rare_quantum_factor_vanishes {J t : ℝ} (tp : 0 < t) (gap : t < J) :
    Tendsto (fun β=>rareQuantumFactor β J t) atTop (𝓝 0) := by
  have h := (true_high_critical_ratio_vanishes gap).const_mul (Real.exp 9)
  have m := (true_multi_critical_ratio_vanishes (J:=J) (by linarith : 0<J)).div_const foldFactor
  have s : Tendsto (fun β=>tailFactor β J t) atTop (𝓝 0) := by
    simpa [tailFactor] using (h.add m).const_mul (4*rollConstant^2)
  have q := actual_quantum_critical_ratio_tends_one (J:=J) tp
  have oq := (s.div q one_ne_zero)
  rw [zero_div] at oq
  apply oq.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with β b
  have q0 := (quantum_positive (J:=J) (by linarith : 0<β) tp).ne'
  change tailFactor β J t/(quantum β J t/Real.exp (-β*criticalActivation J t))=_
  unfold rareQuantumFactor
  rw [amplitude_critical]
  field_simp [q0,Real.exp_ne_zero]
  ring

open scoped Classical in
open C183Bias C183BiasLimit C183BiasStrict C183BiasThermal C183Gradient C183Screened in
open C183Cold C183Dipole C183Local C183First C183LogLaw C183Fair C183Phase in
theorem dilute_amplitude_quantum_read (β J t : ℝ) (L : ℕ) :
    nativeDiluteAmplitude β J t L/quantum β J t=(L:ℝ)*rareQuantumFactor β J t := by
  rw [rareQuantumFactor,amplitude_critical,amplitude_critical]
  ring

open scoped Classical in
open C183Bias C183BiasLimit C183BiasStrict C183BiasThermal C183Gradient C183Screened in
open C183Cold C183Dipole C183Local C183First C183LogLaw C183Fair C183Phase in
theorem actual_quantum_tends_zero {J t : ℝ} (tp : 0 < t) (gap : t < J) :
    Tendsto (fun β=>quantum β J t) atTop (𝓝 0) := by
  have E : 0<criticalActivation J t := by unfold criticalActivation; linarith
  have v : Tendsto (fun β : ℝ=>Real.exp (-β*criticalActivation J t)) atTop (𝓝 0) := by
    have h := (tendsto_const_mul_atTop_of_pos E).2 tendsto_id
    apply (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).congr
    intro β
    change Real.exp (-(criticalActivation J t*β))=_
    congr 1
    ring
  have r := v.mul (actual_quantum_critical_ratio_tends_one (J:=J) tp)
  rw [zero_mul] at r
  apply r.congr
  intro β
  field_simp [Real.exp_ne_zero]

open scoped Classical in
open C183Bias C183BiasLimit C183BiasStrict C183BiasThermal C183Gradient C183Screened in
open C183Cold C183Dipole C183Local C183First C183LogLaw C183Fair C183Phase in
private theorem cubic_beats_activation (a E : ℝ) (h0 : 0 < a) :
    Tendsto (fun β=>Real.exp (-a*β^3)*Real.exp (β*E)) atTop (𝓝 0) := by
  have x3 : Tendsto (fun β : ℝ=>β^3) atTop atTop := tendsto_pow_atTop (by decide : (3:ℕ)≠0)
  have xp := (tendsto_const_mul_atTop_of_pos (by linarith : 0<a/2)).2 x3
  have up : Tendsto (fun β=>Real.exp (-(a/2)*β^3)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp xp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
  · exact Eventually.of_forall (fun _=>by positivity)
  · filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*E/a)] with β b h
    rw [←Real.exp_add,Real.exp_le_exp]
    have x : 2*E≤β*a := (div_le_iff₀ h0).mp h
    have b0 : 0≤β := by linarith
    have b2 : β≤β^2 := by nlinarith [mul_nonneg b0 (sub_nonneg.mpr b)]
    nlinarith only [mul_le_mul_of_nonneg_right x b0,
      mul_le_mul_of_nonneg_right b2 (mul_nonneg h0.le b0)]

open scoped Classical in
open C183Bias C183BiasLimit C183BiasStrict C183BiasThermal C183Gradient C183Screened in
open C183Cold C183Dipole C183Local C183First C183LogLaw C183Fair C183Phase in
theorem actual_cubic_mass_beats_native_quantum {J t : ℝ} (tp : 0 < t) (gap : t < J) :
    Tendsto (fun β=>coldMassError β J t/quantum β J t) atTop (𝓝 0) := by
  let E := criticalActivation J t
  let d := (J-t)/2
  have d0 : 0<d := by unfold d; linarith
  have W : Tendsto (fun β=>phaseWrongError β J t*Real.exp (β*E)) atTop (𝓝 0) := by
    have h := (cubic_beats_activation ((J-t)/4) E (by linarith)).const_mul 2
    simpa [phaseWrongError,mul_assoc] using h
  have N : Tendsto (fun β=>coldLongError β J t*Real.exp (β*E)) atTop (𝓝 0) := by
    have cc := (tendsto_const_mul_atTop_of_pos d0).2
      (tendsto_pow_atTop (by decide : (3:ℕ)≠0) : Tendsto (fun β : ℝ=>β^3) atTop atTop)
    have little : Tendsto (fun β=>4*Real.exp (-d*β^3)) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp cc).const_mul 4
      simpa only [Function.comp_def,neg_mul,mul_zero] using h
    have upper := (cubic_beats_activation d E d0).const_mul 16
    rw [mul_zero] at upper
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    · exact Eventually.of_forall fun β=>by
        unfold coldLongError
        have one : 1≤Real.exp (4*Real.exp (-((J-t)/2)*β^3)) := by
          rw [←Real.exp_zero,Real.exp_le_exp]
          positivity
        exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr one)) (by positivity)
    · filter_upwards [little.eventually (Iic_mem_nhds (by norm_num : (0:ℝ)<1))] with β h
      let x := 4*Real.exp (-d*β^3)
      have x0 : 0≤x := by unfold x; positivity
      have x1 : |x|≤1 := by rw [abs_of_nonneg x0]; exact h
      have b := le_abs_self (Real.exp x-1) |>.trans (Real.abs_exp_sub_one_le x1)
      rw [abs_of_nonneg x0] at b
      change 2*(Real.exp x-1)*Real.exp (β*E)≤16*(Real.exp (-d*β^3)*Real.exp (β*E))
      calc
        _≤(2*(2*x))*Real.exp (β*E) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (by norm_num)) (by positivity)
        _=_ := by unfold x; ring
  have sum := W.add N
  rw [zero_add] at sum
  have ss : Tendsto (fun β=>coldMassError β J t*Real.exp (β*E)) atTop (𝓝 0) := by
    apply sum.congr
    intro β
    unfold coldMassError
    ring
  have qq := ss.div (actual_quantum_critical_ratio_tends_one (J:=J) tp) one_ne_zero
  rw [zero_div] at qq
  apply qq.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with β b
  have q0 := (quantum_positive (J:=J) (by linarith : 0<β) tp).ne'
  change (coldMassError β J t*Real.exp (β*E))/(quantum β J t/Real.exp (-β*E))=_
  rw [show -β*E= -(β*E) by ring,Real.exp_neg]
  field_simp [Real.exp_ne_zero,q0]

variable {L : ℕ} [NeZero L]

open scoped Classical in
open C183Bias C183BiasLimit C183BiasStrict C183BiasThermal C183Gradient C183Screened in
open C183Cold C183Dipole C183Local C183First C183LogLaw C183Fair C183Phase in
theorem native_word_square_tail (p : I) (F : (Site L → Bool) → ℝ) {z : ℝ} (z0 : 0 < z) :
    gridEvent (fun _ : Site L=>p) (fun a=>z < |F a|)≤expect p (fun a=>(F a)^2)/z^2 := by
  change expect p (fun a=>if z < |F a| then 1 else 0)≤_
  have h : expect p (fun a=>(z^2)⁻¹*(F a)^2)=expect p (fun a=>(F a)^2)/z^2 := by
    rw [expect_const_mul,inv_mul_eq_div]
  rw [←h]
  unfold C183Bias.expect gridExpectation
  apply bitExpect_mono
  intro w
  dsimp only
  split_ifs with h
  · rw [inv_mul_eq_div]
    apply (le_div_iff₀ (sq_pos_of_pos z0)).2
    rw [one_mul]
    exact (pow_le_pow_left₀ z0.le h.le _).trans_eq (sq_abs _)
  · positivity

open scoped Classical in
open C183Bias C183BiasLimit C183BiasStrict C183BiasThermal C183Gradient C183Screened in
open C183Cold C183Dipole C183Local C183First C183LogLaw C183Fair C183Phase in
/-- The actual finite strict Gibbs log odds divided by the native domino coefficient. -/
def strictRareRatio (β J t : ℝ) (a : Site L → Bool) : ℝ := strictOdds β J t a/quantum β J t

open scoped Classical in
open C183Bias C183BiasLimit C183BiasStrict C183BiasThermal C183Gradient C183Screened in
open C183Cold C183Dipole C183Local C183First C183LogLaw C183Fair C183Phase in
omit [NeZero L] in
/-- The pushforward under strict log odds divided by the domino coefficient. At side zero it is a
point mass at zero. -/
def nativeStrictRareMeasure (p : I) (β J t : ℝ) (L : ℕ) : Measure ℝ :=
  if h : L=0 then Measure.dirac 0 else
    letI : NeZero L := ⟨h⟩
    (biasedWords p (Site L)).map (strictRareRatio β J t)

open scoped Classical in
open C183Bias C183BiasLimit C183BiasStrict C183BiasThermal C183Gradient C183Screened in
open C183Cold C183Dipole C183Local C183First C183LogLaw C183Fair C183Phase in
omit [NeZero L] in
theorem nativeStrictRareMeasure_prob (p : I) (β J t : ℝ) (L : ℕ) :
    IsProbabilityMeasure (nativeStrictRareMeasure p β J t L) := by
  unfold nativeStrictRareMeasure
  split
  · infer_instance
  · rename_i h
    let : NeZero L := ⟨h⟩
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_of_finite _).aemeasurable).mpr inferInstance

open scoped Classical in
open C183Bias C183BiasLimit C183BiasStrict C183BiasThermal C183Gradient C183Screened in
open C183Cold C183Dipole C183Local C183First C183LogLaw C183Fair C183Phase in
omit [NeZero L] in
/-- The probability law of the strict log odds divided by the native domino coefficient. -/
def nativeStrictRareLaw (p : I) (β J t : ℝ) (L : ℕ) : ProbabilityMeasure ℝ :=
  ⟨nativeStrictRareMeasure p β J t L,nativeStrictRareMeasure_prob p β J t L⟩

open scoped Classical in
open C183Bias C183BiasLimit C183BiasStrict C183BiasThermal C183Gradient C183Screened in
open C183Cold C183Dipole C183Local C183First C183LogLaw C183Fair C183Phase in
theorem nativeStrictRareLaw_actual (p : I) (β J t : ℝ) :
    (nativeStrictRareLaw p β J t L : Measure ℝ)=
      (biasedWords p (Site L)).map (strictRareRatio β J t) := by
  change nativeStrictRareMeasure p β J t L=_
  unfold nativeStrictRareMeasure
  rw [dite_eq_right (NeZero.ne L)]

end C183RareStrict
