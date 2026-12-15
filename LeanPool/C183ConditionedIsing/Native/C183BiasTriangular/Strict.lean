/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183BiasTriangular.Block
public import LeanPool.C183ConditionedIsing.Native.C183RareStrict.Rates
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! DRE9 arbitrary homogeneous-bias Gaussian crossover for true strict Gibbs
sector odds. All comparisons take place on the same physical mark word. -/

@[expose] public section

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory unitInterval
namespace C183BiasTriangular
variable {L : ℕ} [NeZero L]

open scoped Classical NNReal in
open C183Bias C183BiasLimit C183BiasStrict C183RareStrict C183BiasThermal C183BiasLong in
open C183Gradient C183Screened C183Cold C183Dipole C183Local C183Reach C183First C183LogLaw in
open C183Fair C183Phase C183Skeleton C183Walls in
private theorem triangular_remainder_tail {β J t e : ℝ} (tp : 0 < t) (b : 1 ≤ β)
    (L4 : 4 ≤ L) (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (R6 : 6 < R) (small : 2 * R < L) (p : I) (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1) (e0 : 0 < e) :
    gridEvent (fun _ : Site L=>p) (fun a=>e < |emptyRemainder β J t r a|)≤
      (currentScale p β J t L * rareQuantumFactor β J t)^2/(4*e^2) := by
  refine (native_word_square_tail p _ e0).trans ?_
  have h := actual_dilute_empty_variance tp.le L4 H r poly R6 small p p0 p1
  apply (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq
  have q := quantum_positive (J:=J) (by linarith : 0<β) tp
  have amp := (div_eq_iff q.ne').mp (dilute_amplitude_quantum_read β J t L)
  have sd : siteStandardDeviation p^2=4*exposure p^3 := by
    change Real.sqrt (4*exposure p^3)^2=4*exposure p^3
    exact Real.sq_sqrt (mul_nonneg (by norm_num) (pow_nonneg (exposure_pos p p0 p1).le _))
  rw [amp,mul_pow,mul_pow,currentScale,mul_pow,mul_pow,sd]
  field_simp [e0.ne']

open scoped Classical NNReal in
open C183Bias C183BiasLimit C183BiasStrict C183RareStrict C183BiasThermal C183BiasLong in
open C183Gradient C183Screened C183Cold C183Dipole C183Local C183Reach C183First C183LogLaw in
open C183Fair C183Phase C183Skeleton C183Walls in
/-- Actual same-word transfer at the critical cubic bias scale (including
when the common Bernoulli parameter approaches an endpoint). -/
theorem actual_triangular_strict_to_current_tail {β J t e B M c : ℝ}
    (b : 1 ≤ β) (tp : 0 < t) (gap : t < J) (large : 32 / (J - t) ^ 3 ≤ β)
    (L4 : 4 ≤ L) (H : scalarNativeRowSmall β J t 5)
    (r : ⌈β ^ 2⌉₊ ≤ L) (R6 : 6 < ⌈β ^ 2⌉₊) (small : 2 * ⌈β ^ 2⌉₊ < L)
    (p : I) (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1) (M0 : 0 < M) (e0 : 0 < e)
    (sc : |currentScale p β J t L| ≤ B)
    (approx : |currentScale p β J t L - c| * M ≤ e)
    (wsmall : coldMassError β J t * (1 + Real.exp (B * M + e)) ≤ 1 / 2)
    (werr : 4 * coldMassError β J t * (1 + Real.exp (B * M + e)) ≤ e)
    (hLong : gridEvent (fun _ : Site L=>p) (nativeLongBad β J t r)≤4/(L:ℝ)^3) :
    gridEvent (fun _ : Site L=>p) (fun a=>3*e < |strictOdds β J t a-c*nativeStandardCurrent p a|)≤
      (4/(L:ℝ)^3 +
        (currentScale p β J t L * rareQuantumFactor β J t)^2/(4*e^2))+(M^2)⁻¹ := by
  let P := nativeLongBad β J t r
  let Q (a : Site L→Bool) := e < |emptyRemainder β J t r a|
  let U (a : Site L→Bool) := M < |nativeStandardCurrent p a|
  have hQ := triangular_remainder_tail tp b L4 H r le_rfl R6 small p p0 p1 e0
  have hU := same_bias_current_tail (by omega : 3≤L) p p0 p1 M0
  have subset (a : Site L→Bool)
      (bad : 3*e < |strictOdds β J t a-c*nativeStandardCurrent p a|) :
      (P a ∨ Q a) ∨ U a := by
    by_contra! h
    let S := currentScale p β J t L
    let X := nativeStandardCurrent p a
    let G := strictOdds β J t a
    let F := actualEmptyLogOdds β J t (curryMarks a) r
    let Rem := emptyRemainder β J t r a
    have scale : S*X=quantum β J t*verticalCurrent (curryMarks a) :=
      native_scale_comp p0 p1 β J t a
    have fr : F=S*X+Rem := by unfold F Rem emptyRemainder; rw [scale]; ring
    have rem : |Rem|≤e := le_of_not_gt h.1.2
    have cur : |X|≤M := le_of_not_gt h.2
    have SBound : |S*X|≤B*M := by
      rw [abs_mul]
      exact mul_le_mul sc cur (abs_nonneg _) ((abs_nonneg _).trans sc)
    have win : |F|≤B*M+e := by
      rw [fr]
      exact (abs_add_le _ _).trans (add_le_add SBound rem)
    have ol : |G-F|≤e :=
      (strict_empty_on_cubic_good_word b tp.le gap large a r (le_of_not_gt h.1.1) win wsmall).trans
        werr
    have rho : |(S-c)*X|≤e := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left cur (abs_nonneg _)).trans approx
    have tot : |G-c*X|≤3*e := calc
      _=|(G-F)+Rem+(S-c)*X| := by rw [fr]; congr 1; ring
      _≤|(G-F)+Rem|+|(S-c)*X| := abs_add_le _ _
      _≤(|G-F|+|Rem|)+|(S-c)*X| := add_le_add (abs_add_le _ _) le_rfl
      _≤(e+e)+e := by gcongr
      _=_ := by ring
    exact (not_lt_of_ge tot) bad
  calc
    _≤gridEvent (fun _ : Site L=>p) (fun a=>(P a ∨ Q a) ∨ U a) := included_grid_events subset
    _≤gridEvent (fun _ : Site L=>p) (fun a=>P a ∨ Q a)+gridEvent (fun _ : Site L=>p) U :=
      union_grid_le p _ _
    _≤_ := add_le_add ((union_grid_le p _ _).trans (add_le_add hLong hQ)) hU

open scoped Classical NNReal in
open C183Bias C183BiasLimit C183BiasStrict C183RareStrict C183BiasThermal C183BiasLong in
open C183Gradient C183Screened C183Cold C183Dipole C183Local C183Reach C183First C183LogLaw in
open C183Fair C183Phase C183Skeleton C183Walls in
omit [NeZero L] in
private theorem actual_positive_critical_exposure {J t s : ℝ} (tp : 0 < t) (gap : t < J)
    (s0 : 0 < s) (p : ℝ → I) (Lβ : ℝ → ℕ)
    (critical : Tendsto (fun β => currentScale (p β) β J t (Lβ β)) atTop (𝓝 s)) :
    (∀ᶠ β : ℝ in atTop, 0<(p β:ℝ) ∧ (p β:ℝ)<1 ∧ 0<siteVariance (p β)) ∧
    Tendsto (fun β=>(Lβ β:ℝ)*siteStandardDeviation (p β)) atTop atTop := by
  have hc := critical.eventually (Ioi_mem_nhds (show s/2<s by linarith))
  constructor
  · filter_upwards [eventually_ge_atTop (1:ℝ),hc] with β _ h
    have hs : 0<currentScale (p β) β J t (Lβ β) :=
      (by positivity : 0<s/2).trans (Set.mem_Ioi.mp h)
    have p0 : 0<(p β:ℝ) := by
      rcases lt_or_eq_of_le (p β).property.1 with h|h
      · exact h
      · exfalso
        have h0 : (p β:ℝ)=0 := h.symm
        simp [currentScale,siteStandardDeviation,siteVariance,h0] at hs
    have p1 : (p β:ℝ)<1 := by
      rcases lt_or_eq_of_le (p β).property.2 with h|h
      · exact h
      · exfalso
        simp [currentScale,siteStandardDeviation,siteVariance,h] at hs
    exact ⟨p0,p1,mul_pos (by norm_num) (pow_pos (mul_pos p0 (sub_pos.mpr p1)) _)⟩
  · refine tendsto_atTop.2 (fun B=>?_ )
    let M := 1+|B|
    have M0 : 0<M := by unfold M; positivity
    have cold := (actual_quantum_tends_zero tp gap).eventually
      (Iio_mem_nhds (show (0:ℝ)<s/(2*M) by positivity))
    filter_upwards [eventually_ge_atTop (1:ℝ),hc,cold] with β b sc q
    have mB : B≤M := (le_abs_self B).trans (by unfold M; linarith)
    apply mB.trans
    have qp := quantum_positive (J:=J) (show 0<β by linarith) tp
    have qM : quantum β J t*M < s/2 := by
      have h := (lt_div_iff₀ (show 0<2*M by positivity)).1 (Set.mem_Iio.mp q)
      linarith only [show quantum β J t*(2*M)=2*(quantum β J t*M) by ring,h]
    have prod : s/2 < quantum β J t*((Lβ β:ℝ)*siteStandardDeviation (p β)) := by
      simpa [currentScale,mul_assoc] using Set.mem_Ioi.mp sc
    exact ((mul_lt_mul_iff_right₀ qp).1 (qM.trans prod)).le

open scoped Classical NNReal in
open C183Bias C183BiasLimit C183BiasStrict C183RareStrict C183BiasThermal C183BiasLong in
open C183Gradient C183Screened C183Cold C183Dipole C183Local C183Reach C183First C183LogLaw in
open C183Fair C183Phase C183Skeleton C183Walls in
omit [NeZero L] in
private theorem strict_triangular_char_transfer {J t K s : ℝ}
    (tp : 0 < t) (gap : t < J) (s0 : 0 < s) (p : ℝ → I) (Lβ : ℝ → ℕ)
    (volume : ∀ᶠ β : ℝ in atTop, 4 ≤ Lβ β ∧ Real.log (Lβ β : ℝ) ≤ K * β)
    (side : Tendsto Lβ atTop atTop)
    (fit : ∀ᶠ β : ℝ in atTop, 2 * ⌈β ^ 2⌉₊ < Lβ β)
    (critical : Tendsto (fun β => currentScale (p β) β J t (Lβ β)) atTop (𝓝 s))
    (u : ℝ) :
    Tendsto (fun β=>dist (charFun (nativeStrictOddsLaw (p β) β J t (Lβ β) : Measure ℝ) u)
      (charFun (normalizedCurrentLaw (p β) (Lβ β) : Measure ℝ) (s*u))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε ε0
  let e := ε/(12*(1+|u|))
  let M := 1+16/ε
  let B := 1+s
  let A := B*M+e
  have e0 : 0<e := div_pos ε0 (by positivity)
  have M1 : 1≤M := by unfold M; linarith [div_pos (by norm_num : (0:ℝ)<16) ε0]
  have M0 : 0<M := zero_lt_one.trans_le M1
  have eu : |u| *(3*e)≤ε/4 := by
    have h : e*(12*(1+|u|))=ε := div_mul_cancel₀ _ (by positivity)
    nlinarith only [h,e0.le]
  have hm : (M^2)⁻¹≤ε/16 := by
    rw [←one_div]
    apply (div_le_iff₀ (sq_pos_of_pos M0)).2
    have Mr : M*ε=ε+16 := by unfold M; field_simp [ε0.ne']
    have Ms : M≤M^2 := by nlinarith only [M1,mul_nonneg M0.le (sub_nonneg.mpr M1)]
    nlinarith only [Mr,ε0.le,mul_le_mul_of_nonneg_right Ms ε0.le]
  have abss := (continuous_abs.tendsto s).comp critical
  have escale := abss.eventually (Iio_mem_nhds
    (show |s|<B by unfold B; rw [abs_of_pos s0]; linarith))
  have diff := ((continuous_abs.tendsto (s-s)).comp
    (critical.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ=>s) atTop (𝓝 s)))).mul_const M
  have lead : ∀ᶠ β : ℝ in atTop,|currentScale (p β) β J t (Lβ β)-s| * M≤e := by
    simpa using (diff.eventually (Iic_mem_nhds (show |s-s| * M<e by simpa using e0)))
  have cold := (coldMassError_zero gap).mul_const (1+Real.exp A)
  rw [zero_mul] at cold
  have ew := cold.eventually (Iic_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  have ewor := (cold.const_mul 4).eventually (Iic_mem_nhds (show 4*(0:ℝ)<e by simpa using e0))
  have Lreal : Tendsto (fun β : ℝ=>(Lβ β:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp side
  have ratio : Tendsto (fun β=>4/(Lβ β:ℝ)^3) atTop (𝓝 0) := by
    have r := ((tendsto_inv_atTop_zero.comp Lreal).pow 3).const_mul (4:ℝ)
    simpa [inv_pow,div_eq_mul_inv] using r
  have srem := ((critical.mul (actual_rare_quantum_factor_vanishes tp gap)).pow 2).div_const (4*e^2)
  simp only [mul_zero,zero_pow (by norm_num : (2:ℕ)≠0),zero_div] at srem
  have et := (ratio.add srem).eventually (Iio_mem_nhds (show (0:ℝ)+0<ε/8 by linarith only [ε0]))
  have large0 := eventually_ge_atTop (max (3:ℝ) (32/(J-t)^3))
  filter_upwards [volume,fit,large0,escale,lead,ew,ewor,et,
    (actual_positive_critical_exposure tp gap s0 p Lβ critical).1,
    scalar_polynomial_reserve_is_eventually_small tp.le gap 5,
    joint_cold_common_bias_actual_long_wall_mass tp.le gap Lβ volume]
    with β vol fit big sc ap win small es pv smallRow longs
  let L := Lβ β
  have L4 : 4≤L := vol.1
  let : NeZero L := ⟨by omega⟩
  let R : ℕ := ⌈β^2⌉₊
  have fitR : 2*R<L := fit
  have r : R≤L := by omega
  have b3 : 3≤β := (le_max_left _ _).trans big
  have b : 1≤β := (by norm_num : (1:ℝ)≤3).trans b3
  have large : 32/(J-t)^3≤β := (le_max_right _ _).trans big
  have R6 : 6<R := by
    have h : (6:ℝ)<β^2 := by nlinarith
    exact_mod_cast h.trans_le (Nat.le_ceil (β^2))
  have hLong : gridEvent (fun _ : Site L=>p β) (nativeLongBad β J t r)≤4/(L:ℝ)^3 :=
    longs L rfl r (p β)
  have prob := actual_triangular_strict_to_current_tail b tp gap large L4 smallRow r R6 fitR
    (p β) pv.1 pv.2.1 M0 e0 (Set.mem_Iio.mp sc).le ap win (by simpa only [A,
      mul_assoc] using small) hLong
  have qof := same_bias_characteristic_cut (p β) (strictOdds β J t)
    (fun a : Site L→Bool=>s*nativeStandardCurrent (p β) a) u (3*e) (by positivity)
  change dist (dist (charFun (nativeStrictOddsLaw (p β) β J t L : Measure ℝ) u)
      (charFun (normalizedCurrentLaw (p β) L : Measure ℝ) (s*u))) 0<ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,nativeStrictOddsLaw_actual,
    normalizedCurrentLaw_measure]
  change dist (charFun ((biasedWords (p β) (Site L)).map (strictOdds β J t)) u)
      (charFun ((biasedWords (p β) (Site L)).map (nativeStandardCurrent (p β))) (s*u))<ε
  rw
    [←charFun_map_mul_comp (measurable_of_finite (nativeStandardCurrent (L:=L) (p β))).aemeasurable]
  have h := qof.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left prob (by norm_num)))
  have err : 4/(L:ℝ)^3+
      (currentScale (p β) β J t L * rareQuantumFactor β J t)^2/(4*e^2)<ε/8 :=
    Set.mem_Iio.mp es
  linarith only [h,eu,hm,err,ε0]

open scoped Classical NNReal in
open C183Bias C183BiasLimit C183BiasStrict C183RareStrict C183BiasThermal C183BiasLong in
open C183Gradient C183Screened C183Cold C183Dipole C183Local C183Reach C183First C183LogLaw in
open C183Fair C183Phase C183Skeleton C183Walls in
/-- The centered real Gaussian probability law with variance `s^2`. -/
def criticalGaussianLaw (s : ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (Real.toNNReal (s^2)),inferInstance⟩

open scoped Classical NNReal in
open C183Bias C183BiasLimit C183BiasStrict C183RareStrict C183BiasThermal C183BiasLong in
open C183Gradient C183Screened C183Cold C183Dipole C183Local C183Reach C183First C183LogLaw in
open C183Fair C183Phase C183Skeleton C183Walls in
omit [NeZero L] in
/-- Original DRE9 varying-bias crossover: the true strict magnetization
sector Gibbs log odds under the physical homogeneous Bernoulli marks tend
weakly to `N(0,s²)`. The critical scale is the exact native domino quantum
times `2 L (p(1-p))^(3/2)`, with no convergence or nondegeneracy assumption
on the sequence of mark biases itself. -/
theorem actual_varying_bias_strict_gibbs_gaussian {J t K s : ℝ}
    (tp : 0 < t) (gap : t < J) (s0 : 0 < s) (p : ℝ → I) (Lβ : ℝ → ℕ)
    (volume : ∀ᶠ β : ℝ in atTop, 4 ≤ Lβ β ∧ Real.log (Lβ β : ℝ) ≤ K * β)
    (side : Tendsto Lβ atTop atTop)
    (fit : ∀ᶠ β : ℝ in atTop, 2 * ⌈β ^ 2⌉₊ < Lβ β)
    (critical : Tendsto (fun β => currentScale (p β) β J t (Lβ β)) atTop (𝓝 s)) :
    Tendsto (fun β=>nativeStrictOddsLaw (p β) β J t (Lβ β)) atTop
      (𝓝 (criticalGaussianLaw s)) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro v hv
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro u
  have ex := actual_positive_critical_exposure tp gap s0 p Lβ critical
  have tr := strict_triangular_char_transfer tp gap s0 p Lβ volume side fit critical u
  have cf := actual_triangular_native_current_char p Lβ
    (ex.1.mono (fun _ h=>h.2.2)) side ex.2 (s*u)
  have eq : charFun (standardGaussian : Measure ℝ) (s*u) =
      charFun (criticalGaussianLaw s : Measure ℝ) u := by
    change charFun (gaussianReal 0 (1:ℝ≥0)) (s*u)=charFun (gaussianReal 0 (Real.toNNReal (s^2))) u
    rw [charFun_gaussianReal,charFun_gaussianReal]
    congr 1
    simp only [Real.coe_toNNReal _ (sq_nonneg _)]
    push_cast
    ring
  rw [eq] at cf
  exact (tendsto_of_tendsto_of_dist cf (tr.congr (fun _=>dist_comm _ _))).comp hv

end C183BiasTriangular
