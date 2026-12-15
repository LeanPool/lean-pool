/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183BiasLong.LongMass
public import LeanPool.C183ConditionedIsing.Native.C183BiasThermal.Remainder
public import LeanPool.C183ConditionedIsing.Native.C183BiasLimit.FixedBias
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Same-word comparison for the original strict Gibbs log odds on the
fixed interior-bias critical torus. The high-probability cutoff is taken
in the actual finite mark law, not in a copied limiting experiment. -/

@[expose] public section

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory unitInterval
namespace C183BiasStrict
variable {L : ℕ} [NeZero L]

open scoped Classical NNReal in
open C183BiasLimit C183BiasThermal C183BiasLong C183Gradient C183Phase C183Fair in
open C183Dipole C183Cold C183Screened C183Blocks C183Walls C183Skeleton in
/-- The vertical current divided by the side length and the bulk standard deviation. -/
def nativeStandardCurrent (p : I) (a : Site L → Bool) : ℝ :=
  verticalCurrent (curryMarks a)/((L:ℝ)*siteStandardDeviation p)

open scoped Classical NNReal in
open C183BiasLimit C183BiasThermal C183BiasLong C183Gradient C183Phase C183Fair in
open C183Dipole C183Cold C183Screened C183Blocks C183Walls C183Skeleton in
/-- Strict Gibbs sector log odds for the given site-indexed mark word. -/
def strictOdds (β J t : ℝ) (a : Site L → Bool) : ℝ :=
  actualOdds β J t (curryMarks a)

open scoped Classical NNReal in
open C183BiasLimit C183BiasThermal C183BiasLong C183Gradient C183Phase C183Fair in
open C183Dipole C183Cold C183Screened C183Blocks C183Walls C183Skeleton in
/-- The factor multiplying the standardized current in the log-odds approximation. -/
def currentScale (p : I) (β J t : ℝ) (L : ℕ) : ℝ :=
  (quantum β J t*(L:ℝ))*siteStandardDeviation p

open scoped Classical NNReal in
open C183BiasLimit C183BiasThermal C183BiasLong C183Gradient C183Phase C183Fair in
open C183Dipole C183Cold C183Screened C183Blocks C183Walls C183Skeleton in
theorem current_std_positive (p : I) (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1) :
    0<siteStandardDeviation p := by
  unfold siteStandardDeviation siteVariance
  exact Real.sqrt_pos.2 (mul_pos (by norm_num) (pow_pos (mul_pos p0 (sub_pos.2 p1)) _))

open scoped Classical NNReal in
open C183BiasLimit C183BiasThermal C183BiasLong C183Gradient C183Phase C183Fair in
open C183Dipole C183Cold C183Screened C183Blocks C183Walls C183Skeleton in
private theorem finiteInt {E : Type*} [NormedAddCommGroup E]
    (p : I) (f : (Site L → Bool) → E) : Integrable f (biasedWords p (Site L)) := by
  rw [←integrableOn_univ]
  exact IntegrableOn.of_finite Set.finite_univ

open scoped Classical NNReal in
open C183BiasLimit C183BiasThermal C183BiasLong C183Gradient C183Phase C183Fair in
open C183Dipole C183Cold C183Screened C183Blocks C183Walls C183Skeleton in
private theorem normalized_current_moment (L3 : 3 ≤ L) (p : I)
    (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1) :
    (∫ a, (nativeStandardCurrent p a)^2 ∂biasedWords p (Site L))=1 := by
  have sd := current_std_positive p p0 p1
  have S := (C183Bias.exact_biased_vertical_current L3 p).2
  rw [actual_bias_expectation_integral] at S
  unfold nativeStandardCurrent
  simp_rw [div_pow,div_eq_mul_inv,mul_comm _ (((L:ℝ)*siteStandardDeviation p)^2)⁻¹,
    integral_const_mul]
  rw [S,mul_pow,show siteStandardDeviation p^2=siteVariance p from Real.sq_sqrt (by
    unfold siteVariance
    positivity)]
  have lp : (0:ℝ)<L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have sp : 0<siteVariance p := by unfold siteVariance; positivity
  unfold siteVariance at *
  field_simp [lp.ne',sp.ne']

open scoped Classical NNReal in
open C183BiasLimit C183BiasThermal C183BiasLong C183Gradient C183Phase C183Fair in
open C183Dipole C183Cold C183Screened C183Blocks C183Walls C183Skeleton in
theorem same_bias_current_tail (L3 : 3 ≤ L) (p : I) (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1)
    {M : ℝ} (M0 : 0 < M) :
    gridEvent (fun _ : Site L=>p) (fun a=>M< |nativeStandardCurrent p a|) ≤ (M^2)⁻¹ := by
  change C183Bias.expect p (fun a=>if M < |nativeStandardCurrent p a| then 1 else 0)≤_
  rw [actual_bias_expectation_integral]
  have bound (a : Site L→Bool) :
      (if M < |nativeStandardCurrent p a| then (1:ℝ) else 0)≤
        (M^2)⁻¹*(nativeStandardCurrent p a)^2 := by
    split_ifs with h
    · rw [inv_mul_eq_div]
      apply (le_div_iff₀ (sq_pos_of_pos M0)).2
      rw [one_mul]
      exact (pow_le_pow_left₀ M0.le h.le 2).trans_eq (sq_abs _)
    · positivity
  calc
    _≤∫ a,(M^2)⁻¹*(nativeStandardCurrent p a)^2 ∂biasedWords p (Site L) :=
      integral_mono (finiteInt p _) (finiteInt p _) bound
    _=(M^2)⁻¹ := by rw [integral_const_mul,normalized_current_moment L3 p p0 p1,mul_one]

open scoped Classical NNReal in
open C183BiasLimit C183BiasThermal C183BiasLong C183Gradient C183Phase C183Fair in
open C183Dipole C183Cold C183Screened C183Blocks C183Walls C183Skeleton in
theorem union_grid_le (p : I) (P Q : (Site L → Bool) → Prop) :
    gridEvent (fun _ : Site L=>p) (fun a=>P a ∨ Q a)≤
      gridEvent (fun _ : Site L=>p) P+gridEvent (fun _ : Site L=>p) Q := by
  let M (b : Bool) (a : Site L→Bool) := if b then P a else Q a
  have h := grid_union (fun _ : Site L=>p) M
  calc
    _≤gridEvent (fun _ : Site L=>p) (fun a=>∃ b,M b a) :=
      included_grid_events (fun a z=>z.elim (fun h=>⟨true,by simpa [M] using h⟩)
        (fun h=>⟨false,by simpa [M] using h⟩))
    _≤_ := h.trans_eq (by rw [Fintype.sum_bool]; simp [M])

open scoped Classical NNReal in
open C183BiasLimit C183BiasThermal C183BiasLong C183Gradient C183Phase C183Fair in
open C183Dipole C183Cold C183Screened C183Blocks C183Walls C183Skeleton in
/-- The literal same-word characteristic functions can be compared by a
probability cutoff. This avoids a global square-integrability assumption
on the normalized strict-to-empty odds error outside its valid window. -/
theorem same_bias_characteristic_cut (p : I) (F G : (Site L → Bool) → ℝ)
    (u ε : ℝ) (ε0 : 0 ≤ ε) :
    dist (charFun ((biasedWords p (Site L)).map F) u)
      (charFun ((biasedWords p (Site L)).map G) u)≤
        |u| *ε+2*gridEvent (fun _ : Site L=>p) (fun a=>ε < |F a-G a|) := by
  let μ := biasedWords p (Site L)
  let f (a : Site L→Bool) := Complex.exp ((u:ℂ)*(F a:ℂ)*Complex.I)
  let g (a : Site L→Bool) := Complex.exp ((u:ℂ)*(G a:ℂ)*Complex.I)
  rw [dist_eq_norm,charFun_apply_real,charFun_apply_real,
    integral_map (measurable_of_finite F).aemeasurable (by fun_prop),
    integral_map (measurable_of_finite G).aemeasurable (by fun_prop)]
  change ‖(∫ a,f a ∂μ)-(∫ a,g a ∂μ)‖≤_
  rw [←integral_sub (finiteInt p f) (finiteInt p g)]
  let H (a : Site L→Bool) : ℝ := if ε < |F a-G a| then 1 else 0
  have h (a : Site L→Bool) : ‖f a-g a‖≤|u| *ε+2*H a := by
    by_cases near : ε < |F a-G a|
    · have unit (x : ℝ) : ‖Complex.exp ((u:ℂ)*(x:ℂ)*Complex.I)‖=1 := by
        rw [Complex.norm_exp]
        simp
      have h2 : ‖f a-g a‖≤2 := calc
        _≤‖f a‖+‖g a‖ := norm_sub_le _ _
        _=2 := by unfold f g; rw [unit,unit]; norm_num
      simpa [H,near] using h2.trans (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) ε0))
    · have d : ‖f a-g a‖≤|u| *|F a-G a| := complex_phase_difference_le u (F a) (G a)
      simpa [H,near] using d.trans (mul_le_mul_of_nonneg_left (le_of_not_gt near) (abs_nonneg _))
  calc
    _≤∫ a,‖f a-g a‖ ∂μ := norm_integral_le_integral_norm _
    _≤∫ a,|u| *ε+2*H a ∂μ := integral_mono (finiteInt p _) (finiteInt p _) h
    _=|u| *ε+2*gridEvent (fun _ : Site L=>p) (fun a=>ε < |F a-G a|) := by
      rw [integral_add (finiteInt p _) (finiteInt p _),integral_const,integral_const_mul]
      have eq : μ.real Set.univ=1 := by simp [μ,Measure.real_def]
      rw [eq,one_smul]
      change _+2*(∫ a,H a ∂μ)=_+2*C183Bias.expect p H
      rw [actual_bias_expectation_integral]

open scoped Classical NNReal in
open C183BiasLimit C183BiasThermal C183BiasLong C183Gradient C183Phase C183Fair in
open C183Dipole C183Cold C183Screened C183Blocks C183Walls C183Skeleton in
/-- The low-temperature bound used for the long-contour mass relative to the empty masses. -/
def coldLongError (β J t : ℝ) : ℝ :=
  2*(Real.exp (4*Real.exp (-((J-t)/2)*β^3))-1)

open scoped Classical NNReal in
open C183BiasLimit C183BiasThermal C183BiasLong C183Gradient C183Phase C183Fair in
open C183Dipole C183Cold C183Screened C183Blocks C183Walls C183Skeleton in
/-- The sum of the wrong-phase and long-contour error bounds. -/
def coldMassError (β J t : ℝ) : ℝ := phaseWrongError β J t+coldLongError β J t

open scoped Classical NNReal in
open C183BiasLimit C183BiasThermal C183BiasLong C183Gradient C183Phase C183Fair in
open C183Dipole C183Cold C183Screened C183Blocks C183Walls C183Skeleton in
theorem coldMassError_nonneg (β J t : ℝ) : 0≤coldMassError β J t := by
  have w : 0≤phaseWrongError β J t := by unfold phaseWrongError; positivity
  have m : 1≤Real.exp (4*Real.exp (-((J-t)/2)*β^3)) := by
    rw [←Real.exp_zero,Real.exp_le_exp]
    positivity
  unfold coldMassError coldLongError
  linarith

open scoped Classical NNReal in
open C183BiasLimit C183BiasThermal C183BiasLong C183Gradient C183Phase C183Fair in
open C183Dipole C183Cold C183Screened C183Blocks C183Walls C183Skeleton in
theorem coldMassError_zero {J t : ℝ} (gap : t < J) :
    Tendsto (fun β=>coldMassError β J t) atTop (𝓝 0) := by
  have u : Tendsto (fun β : ℝ=>β^3) atTop atTop := tendsto_pow_atTop (by decide : (3:ℕ)≠0)
  have ex (c : ℝ) (cp : 0<c) : Tendsto (fun β : ℝ=>Real.exp (-c*β^3)) atTop (𝓝 0) := by
    have ct := (tendsto_const_mul_atTop_of_pos cp).2 u
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp ct
  have W := (ex ((J-t)/4) (by linarith)).const_mul 2
  have E := ((ex ((J-t)/2) (by linarith)).const_mul 4).rexp
  have D := (E.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ=>(1:ℝ)) atTop (𝓝 1))).const_mul 2
  simpa [coldMassError,phaseWrongError,coldLongError] using W.add D

open scoped Classical NNReal in
open C183BiasLimit C183BiasThermal C183BiasLong C183Gradient C183Phase C183Fair in
open C183Dipole C183Cold C183Screened C183Blocks C183Walls C183Skeleton in
theorem strict_empty_on_cubic_good_word {β J t A : ℝ} (b : 1 ≤ β) (t0 : 0 ≤ t)
    (gap : t < J) (large : 32 / (J - t) ^ 3 ≤ β) (a : Site L → Bool) (r : ⌈β ^ 2⌉₊ ≤ L)
    (long : longMass β J t (curryMarks a) ⌈β ^ 2⌉₊ /
      (emptyMass β J t (curryMarks a) r true + emptyMass β J t (curryMarks a) r false) ≤
        coldLongError β J t)
    (window : |actualEmptyLogOdds β J t (curryMarks a) r| ≤ A)
    (small : coldMassError β J t * (1 + Real.exp A) ≤ 1 / 2) :
    |strictOdds β J t a-actualEmptyLogOdds β J t (curryMarks a) r|≤
      4*coldMassError β J t*(1+Real.exp A) := by
  have p := positive_actual_empties t0 (β:=β) (J:=J) (curryMarks a) r true
  have m := positive_actual_empties t0 (β:=β) (J:=J) (curryMarks a) r false
  have d : 0<nativeEmptyTotal β J t (curryMarks a) r := add_pos p m
  have bl := (div_le_iff₀ d).mp long
  have h := native_phase_occupancy_transfer t0 (native_phase_errors_nonnegative β J t).1
    (curryMarks a) r (true_wrong_empty_mass_cubic_bound b t0 gap large (curryMarks a) r) bl
  exact native_strict_log_odds_stable_on_actual_empty_window t0
    (coldMassError_nonneg β J t) _ r window small (fun s=>(h.2 s).1)

open scoped Classical NNReal in
open C183BiasLimit C183BiasThermal C183BiasLong C183Gradient C183Phase C183Fair in
open C183Dipole C183Cold C183Screened C183Blocks C183Walls C183Skeleton in
/-- The law of strict Gibbs sector log odds for iid biased marks, with a point mass at zero for `L =
0`. -/
def nativeStrictOddsMeasure (p : I) (β J t : ℝ) (L : ℕ) : Measure ℝ :=
  if h : L=0 then Measure.dirac 0 else
    letI : NeZero L := ⟨h⟩
    (biasedWords p (Site L)).map (strictOdds β J t)

open scoped Classical NNReal in
open C183BiasLimit C183BiasThermal C183BiasLong C183Gradient C183Phase C183Fair in
open C183Dipole C183Cold C183Screened C183Blocks C183Walls C183Skeleton in
theorem nativeStrictOddsMeasure_probability (p : I) (β J t : ℝ) (L : ℕ) :
    IsProbabilityMeasure (nativeStrictOddsMeasure p β J t L) := by
  unfold nativeStrictOddsMeasure
  split
  · infer_instance
  · rename_i h
    let : NeZero L := ⟨h⟩
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_of_finite _).aemeasurable).mpr inferInstance

open scoped Classical NNReal in
open C183BiasLimit C183BiasThermal C183BiasLong C183Gradient C183Phase C183Fair in
open C183Dipole C183Cold C183Screened C183Blocks C183Walls C183Skeleton in
/-- The strict Gibbs sector log-odds law packaged as a probability measure. -/
def nativeStrictOddsLaw (p : I) (β J t : ℝ) (L : ℕ) : ProbabilityMeasure ℝ :=
  ⟨nativeStrictOddsMeasure p β J t L,nativeStrictOddsMeasure_probability p β J t L⟩

open scoped Classical NNReal in
open C183BiasLimit C183BiasThermal C183BiasLong C183Gradient C183Phase C183Fair in
open C183Dipole C183Cold C183Screened C183Blocks C183Walls C183Skeleton in
/-- The centered Gaussian with variance `(ℓ * siteStandardDeviation p)^2`. -/
def strictCriticalGaussian (p : I) (ℓ : ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (Real.toNNReal ((ℓ*siteStandardDeviation p)^2)),inferInstance⟩

open scoped Classical NNReal in
open C183BiasLimit C183BiasThermal C183BiasLong C183Gradient C183Phase C183Fair in
open C183Dipole C183Cold C183Screened C183Blocks C183Walls C183Skeleton in
theorem nativeStrictOddsLaw_actual (p : I) (β J t : ℝ) (L : ℕ) [NeZero L] :
    (nativeStrictOddsLaw p β J t L : Measure ℝ) =
      (biasedWords p (Site L)).map (strictOdds β J t) := by
  change nativeStrictOddsMeasure p β J t L=_
  unfold nativeStrictOddsMeasure
  rw [dite_eq_right (NeZero.ne L)]

open scoped Classical NNReal in
open C183BiasLimit C183BiasThermal C183BiasLong C183Gradient C183Phase C183Fair in
open C183Dipole C183Cold C183Screened C183Blocks C183Walls C183Skeleton in
/-- The variance used in the strict critical law is exactly the
physical per-origin cubic variance times the limiting activation squared. -/
theorem exact_critical_variance (p : I) (ℓ : ℝ) :
    ((Real.toNNReal ((ℓ*siteStandardDeviation p)^2)):ℝ)=ℓ^2*siteVariance p := by
  have h : 0≤siteVariance p := by
    unfold siteVariance
    exact mul_nonneg (by norm_num) (pow_nonneg
      (mul_nonneg p.property.1 (sub_nonneg.mpr p.property.2)) _)
  rw [Real.coe_toNNReal _ (sq_nonneg _),mul_pow,siteStandardDeviation,Real.sq_sqrt h]

end C183BiasStrict
