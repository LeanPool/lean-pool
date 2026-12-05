/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183RareStrict.Rates
public import LeanPool.C183ConditionedIsing.Native.C183Rare.Limit
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The majority-minus rare law of the original literal strict Gibbs log
odds, on the native activation quantum and actual common marks. -/

@[expose] public section

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory unitInterval
namespace C183RareStrict
variable {L : ℕ} [NeZero L]

open scoped Classical in
open C183Bias C183BiasLimit C183BiasStrict C183Rare C183BiasThermal C183BiasLong in
open C183Gradient C183Screened C183Cold C183Dipole C183Local C183Reach C183First C183LogLaw in
open C183Fair C183Phase in
open C183Skeleton C183Walls in
private theorem p_exposure_le (p : I) : exposure p≤(p:ℝ) := by
  unfold exposure
  exact mul_le_of_le_one_right p.property.1 (by linarith [p.property.1])

open scoped Classical in
open C183Bias C183BiasLimit C183BiasStrict C183Rare C183BiasThermal C183BiasLong in
open C183Gradient C183Screened C183Cold C183Dipole C183Local C183Reach C183First C183LogLaw in
open C183Fair C183Phase in
open C183Skeleton C183Walls in
private theorem remainder_ratio_tail {β J t e : ℝ} (tp : 0 < t) (b : 1 ≤ β)
    (L4 : 4 ≤ L) (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (R6 : 6 < R) (small : 2 * R < L) (p : I) (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1) (e0 : 0 < e) :
    gridEvent (fun _ : Site L=>p) (fun a=>e < |emptyRemainder β J t r a/quantum β J t|)≤
      ((L:ℝ)^2*(p:ℝ)^3)*(rareQuantumFactor β J t)^2/e^2 := by
  have q := quantum_positive (J:=J) (by linarith : 0<β) tp
  have he (a : Site L→Bool) :
      (e < |emptyRemainder β J t r a/quantum β J t|) ↔
      e*quantum β J t< |emptyRemainder β J t r a| := by
    rw [abs_div,abs_of_pos q,lt_div_iff₀ q]
  simp_rw [he]
  refine (native_word_square_tail p _ (mul_pos e0 q)).trans ?_
  have vr := actual_dilute_empty_variance tp.le L4 H r poly R6 small p p0 p1
  apply (div_le_div_of_nonneg_right vr (sq_nonneg _)).trans
  have pe := pow_le_pow_left₀ (exposure_pos p p0 p1).le (p_exposure_le p) 3
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right pe (sq_nonneg _))
    (sq_nonneg _)).trans_eq
  rw [mul_pow e (quantum β J t)]
  calc
    _=(p:ℝ)^3*(nativeDiluteAmplitude β J t L/quantum β J t)^2/e^2 := by
      field_simp [q.ne',e0.ne']
    _=_ := by rw [dilute_amplitude_quantum_read,mul_pow]; ring

open scoped Classical in
open C183Bias C183BiasLimit C183BiasStrict C183Rare C183BiasThermal C183BiasLong in
open C183Gradient C183Screened C183Cold C183Dipole C183Local C183Reach C183First C183LogLaw in
open C183Fair C183Phase in
open C183Skeleton C183Walls in
private theorem current_rare_square_tail (L4 : 4 ≤ L) (p : I) (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1)
    {M : ℝ} (M0 : 0 < M) :
    gridEvent (fun _ : Site L=>p) (fun a=>M < |verticalCurrent (curryMarks a)|)≤
      4*((L:ℝ)^2*(p:ℝ)^3)/M^2 := by
  refine (native_word_square_tail p _ M0).trans ?_
  rw [(exact_biased_vertical_current (by omega : 3≤L) p).2]
  have pp : ((p:ℝ)*(1-(p:ℝ)))^3≤(p:ℝ)^3 :=
    pow_le_pow_left₀ (exposure_pos p p0 p1).le (p_exposure_le p) _
  have h := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left pp (show 0≤4*(L:ℝ)^2 by positivity)) (sq_nonneg M)
  simpa only [mul_assoc] using h

open scoped Classical in
open C183Bias C183BiasLimit C183BiasStrict C183Rare C183BiasThermal C183BiasLong in
open C183Gradient C183Screened C183Cold C183Dipole C183Local C183Reach C183First C183LogLaw in
open C183Fair C183Phase in
open C183Skeleton C183Walls in
/-- The genuine strict ratio and native current are close on the same
finite mark word, with the third-order rare thermal gain. -/
theorem actual_rare_strict_word_tail {β J t M e : ℝ} (tp : 0 < t) (gap : t < J)
    (b : 1 ≤ β) (large : 32 / (J - t) ^ 3 ≤ β) (L4 : 4 ≤ L) (H : scalarNativeRowSmall β J t 5)
    (r : ⌈β ^ 2⌉₊ ≤ L) (R6 : 6 < ⌈β ^ 2⌉₊) (small : 2 * ⌈β ^ 2⌉₊ < L)
    (p : I) (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1) (M0 : 0 < M) (e0 : 0 < e)
    (q1 : quantum β J t ≤ 1)
    (stability : coldMassError β J t * (1 + Real.exp (M + e)) ≤ 1 / 2)
    (strictScale : 4 * (coldMassError β J t / quantum β J t) * (1 + Real.exp (M + e)) ≤ e)
    (hLong : gridEvent (fun _ : Site L=>p) (nativeLongBad β J t r)≤4/(L:ℝ)^3) :
    gridEvent (fun _ : Site L=>p)
      (fun a=>2*e < |strictRareRatio β J t a-verticalCurrent (curryMarks a)|)≤
      (4/(L:ℝ)^3+((L:ℝ)^2*(p:ℝ)^3)*(rareQuantumFactor β J t)^2/e^2)+
        4*((L:ℝ)^2*(p:ℝ)^3)/M^2 := by
  let P := nativeLongBad β J t r
  let Q (a : Site L→Bool) := e < |emptyRemainder β J t r a/quantum β J t|
  let U (a : Site L→Bool) := M < |verticalCurrent (curryMarks a)|
  have q := quantum_positive (J:=J) (by linarith : 0<β) tp
  have included (a : Site L→Bool)
    (bad : 2*e < |strictRareRatio β J t a-verticalCurrent (curryMarks a)|) :
      (P a ∨ Q a) ∨ U a := by
    by_contra! h
    let F := actualEmptyLogOdds β J t (curryMarks a) r
    let B := strictOdds β J t a
    let V := verticalCurrent (curryMarks a)
    let R := emptyRemainder β J t r a
    have rem : |R/quantum β J t|≤e := le_of_not_gt h.1.2
    have v : |V|≤M := le_of_not_gt h.2
    have fr : F=quantum β J t*(V+R/quantum β J t) := by
      unfold F R emptyRemainder V
      field_simp [q.ne']
      ring
    have window : |F|≤M+e := by
      rw [fr,abs_mul,abs_of_pos q]
      exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add v rem)) q.le).trans
        (mul_le_of_le_one_left (by linarith) q1)
    have delta :=
      strict_empty_on_cubic_good_word b tp.le gap large a r (le_of_not_gt h.1.1) window stability
    have qdan : |(B-F)/quantum β J t|≤e := by
      rw [abs_div,abs_of_pos q]
      exact (div_le_div_of_nonneg_right delta q.le).trans (by
        convert strictScale using 1; ring)
    have equal : B/quantum β J t-V=(B-F)/quantum β J t+R/quantum β J t := by
      rw [fr]
      field_simp [q.ne']
      ring
    change 2*e < |B/quantum β J t-V| at bad
    rw [equal] at bad
    exact (not_lt_of_ge ((abs_add_le _ _).trans ((add_le_add qdan rem).trans_eq (by ring)))) bad
  calc
    _≤gridEvent (fun _ : Site L=>p) (fun a=>(P a ∨ Q a) ∨ U a) := included_grid_events included
    _≤gridEvent (fun _ : Site L=>p) (fun a=>P a ∨ Q a)+gridEvent (fun _ : Site L=>p) U :=
      union_grid_le p _ _
    _≤_ := add_le_add ((union_grid_le p _ _).trans (add_le_add hLong
      (remainder_ratio_tail tp b L4 H r le_rfl R6 small p p0 p1 e0)))
      (current_rare_square_tail L4 p p0 p1 M0)

open scoped Classical in
open C183Bias C183BiasLimit C183BiasStrict C183Rare C183BiasThermal C183BiasLong in
open C183Gradient C183Screened C183Cold C183Dipole C183Local C183Reach C183First C183LogLaw in
open C183Fair C183Phase in
open C183Skeleton C183Walls in
omit [NeZero L] in
private theorem actual_rare_strict_char_transfer {J t K τ : ℝ}
    (tp : 0 < t) (gap : t < J) (P : 0 < τ)
    (p : ℝ → I) (Lβ : ℝ → ℕ)
    (volume : ∀ᶠ β : ℝ in atTop, 4 ≤ Lβ β ∧ Real.log (Lβ β : ℝ) ≤ K * β)
    (side : Tendsto Lβ atTop atTop)
    (fit : ∀ᶠ β : ℝ in atTop, 2 * ⌈β ^ 2⌉₊ < Lβ β)
    (small : Tendsto (fun β => (p β : ℝ)) atTop (𝓝 0))
    (rate : Tendsto (fun β => (Lβ β : ℝ) ^ 2 * (p β : ℝ) ^ 3) atTop (𝓝 τ)) (u : ℝ) :
    Tendsto (fun β=>dist (charFun (nativeStrictRareLaw (p β) β J t (Lβ β) : Measure ℝ) u)
      (charFun (nativeRareCurrentLaw (p β) (Lβ β) : Measure ℝ) u)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro δ δ0
  let e := δ/(8*(1+|u|))
  have e0 : 0<e := div_pos δ0 (by positivity)
  have charE : |u| *(2*e)≤δ/4 := by
    have h : e*(8*(1+|u|))=δ := div_mul_cancel₀ _ (by positivity)
    nlinarith only [h,e0.le]
  let Λ := τ+1
  have Λ0 : 0<Λ := by unfold Λ; linarith
  let M := 1+64*Λ/δ
  have M1 : 1≤M := by unfold M; linarith [div_pos (by positivity : 0<64*Λ) δ0]
  have M0 : 0<M := zero_lt_one.trans_le M1
  have tailM : 4*Λ/M^2≤δ/16 := by
    apply (div_le_iff₀ (sq_pos_of_pos M0)).2
    have he : M*δ=δ+64*Λ := by unfold M; field_simp [δ0.ne']
    have sq : M≤M^2 := by nlinarith only [M1,mul_nonneg M0.le (sub_nonneg.mpr M1)]
    nlinarith only [he,δ0.le,mul_le_mul_of_nonneg_right sq δ0.le]
  let A := 1+Real.exp (M+e)
  have r0 := rate.eventually (Ioi_mem_nhds P)
  have rΛ := rate.eventually (Iio_mem_nhds (show τ<Λ by unfold Λ; linarith))
  have pL := small.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
  have scale := ((actual_cubic_mass_beats_native_quantum tp gap).const_mul 4).mul_const A
  have phase := (coldMassError_zero gap).mul_const A
  have q1 := (actual_quantum_tends_zero tp gap).eventually (Iic_mem_nhds (show (0:ℝ)<1 by norm_num))
  have st := phase.eventually (Iic_mem_nhds (show 0*A<(1:ℝ)/2 by simp))
  have se := scale.eventually (Iic_mem_nhds (show 4*0*A<e by simpa using e0))
  have qr := (actual_rare_quantum_factor_vanishes tp gap).pow 2
  have er := (rate.mul qr).div_const (e^2)
  have ld : Tendsto (fun β=>4/(Lβ β:ℝ)^3) atTop (𝓝 0) := by
    have LR : Tendsto (fun β=>(Lβ β:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp side
    simpa [inv_pow,div_eq_mul_inv] using ((tendsto_inv_atTop_zero.comp LR).pow 3).const_mul (4:ℝ)
  have ea := (ld.add er).eventually (Iio_mem_nhds
    (show 0+τ*0^2/e^2<δ/8 by simpa using div_pos δ0 (by norm_num : (0:ℝ)<8)))
  filter_upwards [volume,fit,r0,rΛ,pL,q1,st,se,ea,
    eventually_ge_atTop (max (3:ℝ) (32/(J-t)^3)),
    scalar_polynomial_reserve_is_eventually_small tp.le gap 5,
    joint_cold_common_bias_actual_long_wall_mass tp.le gap Lβ volume]
    with β vol fit hasR Rbound pp qL t1 t2 ea large H mass
  let L := Lβ β
  have L4 : 4≤L := vol.1
  let : NeZero L := ⟨by omega⟩
  let R : ℕ := ⌈β^2⌉₊
  have fit' : 2*R<L := fit
  have r : R≤L := by omega
  have b3 : 3≤β := (le_max_left _ _).trans large
  have b : 1≤β := (by norm_num : (1:ℝ)≤3).trans b3
  have bL : 32/(J-t)^3≤β := (le_max_right _ _).trans large
  have R6 : 6<R := by
    have h : (6:ℝ)<β^2 := by nlinarith
    exact_mod_cast h.trans_le (Nat.le_ceil (β^2))
  have hp0 : 0<(p β:ℝ) := by
    have h : 0<(L:ℝ)^2*(p β:ℝ)^3 := Set.mem_Ioi.mp hasR
    by_contra! h0
    have z : (p β:ℝ)=0 := le_antisymm h0 (p β).property.1
    simp [z] at h
  have hp1 : (p β:ℝ)<1 := Set.mem_Iio.mp pp
  have long : gridEvent (fun _ : Site L=>p β) (nativeLongBad β J t r)≤4/(L:ℝ)^3 :=
    mass L rfl r (p β)
  have native := actual_rare_strict_word_tail tp gap b bL L4 H r R6 fit' (p β) hp0 hp1 M0 e0
    qL t1 t2 long
  have cur : 4*((L:ℝ)^2*(p β:ℝ)^3)/M^2≤δ/16 := by
    apply (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Set.mem_Iio.mp Rbound).le (by norm_num))
      (sq_nonneg M)).trans tailM
  have cf := same_bias_characteristic_cut (p β) (strictRareRatio β J t)
    (fun a : Site L→Bool=>verticalCurrent (curryMarks a)) u (2*e) (by positivity)
  change dist (dist (charFun (nativeStrictRareLaw (p β) β J t L : Measure ℝ) u)
    (charFun (nativeRareCurrentLaw (p β) L : Measure ℝ) u)) 0<δ
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,nativeStrictRareLaw_actual,
    nativeRareCurrentLaw_actual]
  have total := cf.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left native (by norm_num)))
  have sl : 4/(L:ℝ)^3+((L:ℝ)^2*(p β:ℝ)^3)*(rareQuantumFactor β J t)^2/e^2<δ/8 :=
    Set.mem_Iio.mp ea
  linarith only [total,sl,cur,charE,δ0]

open scoped Classical in
open C183Bias C183BiasLimit C183BiasStrict C183Rare C183BiasThermal C183BiasLong in
open C183Gradient C183Screened C183Cold C183Dipole C183Local C183Reach C183First C183LogLaw in
open C183Fair C183Phase in
open C183Skeleton C183Walls in
omit [NeZero L] in
/-- The actual majority-minus rare strict Gibbs log odds divided by their
original exact thermal quantum converge to the native Skellam law. -/
theorem actual_rare_strict_gibbs_skellam {J t K τ : ℝ} (tp : 0 < t) (gap : t < J) (P : 0 < τ)
    (p : ℝ → I) (Lβ : ℝ → ℕ)
    (volume : ∀ᶠ β : ℝ in atTop, 4 ≤ Lβ β ∧ Real.log (Lβ β : ℝ) ≤ K * β)
    (side : Tendsto Lβ atTop atTop)
    (fit : ∀ᶠ β : ℝ in atTop, 2 * ⌈β ^ 2⌉₊ < Lβ β)
    (small : Tendsto (fun β => (p β : ℝ)) atTop (𝓝 0))
    (rate : Tendsto (fun β => (Lβ β : ℝ) ^ 2 * (p β : ℝ) ^ 3) atTop (𝓝 τ)) :
    Tendsto (fun β=>nativeStrictRareLaw (p β) β J t (Lβ β)) atTop
      (𝓝 (signedPoissonLaw (Real.toNNReal (2*τ)))) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro v hv
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro u
  have tr := (actual_rare_strict_char_transfer tp gap P p Lβ volume side fit small rate u).comp hv
  have ul := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp
    (actual_rare_vertical_current_skellam P (p∘v) (Lβ∘v)
      (small.comp hv) (side.comp hv) (rate.comp hv))) u
  apply Metric.tendsto_nhds.2
  intro δ d0
  have a := Metric.tendsto_nhds.1 tr (δ/2) (by positivity)
  have b := Metric.tendsto_nhds.1 ul (δ/2) (by positivity)
  filter_upwards [a,b] with n a b
  simp only [Function.comp_def,Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg] at a
  simp only [Function.comp_def] at b ⊢
  exact
    (dist_triangle _ (charFun (nativeRareCurrentLaw (p (v n)) (Lβ (v n)) : Measure ℝ) u) _).trans_lt
    (by linarith only [a,b])

end C183RareStrict
