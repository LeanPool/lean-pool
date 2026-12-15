/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Blocks.BlockCharacteristic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Compare actual characteristic functions on the same fair word;
the omitted seam and the deterministic block normalization are separate. -/

@[expose] public section

namespace C183Blocks
noncomputable section

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
open scoped ENNReal in
theorem complex_phase_difference_le (u x y : ℝ) :
    ‖Complex.exp ((u:ℂ)*(x:ℂ)*Complex.I)-Complex.exp ((u:ℂ)*(y:ℂ)*Complex.I)‖≤
      |u| *|x-y| := by
  have e : ((u:ℂ)*(x:ℂ)*Complex.I)=
    ((u:ℂ)*(y:ℂ)*Complex.I)+Complex.I*((u*(x-y):ℝ):ℂ) := by push_cast; ring
  rw [e,Complex.exp_add,←mul_sub_one,norm_mul]
  have unit : ‖Complex.exp ((u:ℂ)*(y:ℂ)*Complex.I)‖=1 := by
    rw [←Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  rw [unit,one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=u*(x-y))).trans_eq
    (by rw [Real.norm_eq_abs,abs_mul])

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
open scoped ENNReal in
private theorem fair_real_abs_mean_le_sqrt {I : Type*} [Fintype I] (g : (I → Bool) → ℝ) :
    (∫ a,|g a| ∂literalFairWordMeasure I)≤Real.sqrt (∫ a,(g a)^2 ∂literalFairWordMeasure I) := by
  let c := (1/2:ℝ)^(Fintype.card I)
  have c0 : 0≤c := by unfold c; positivity
  have total : (∑ a : I→Bool,c)=1 := by
    have h := literal_fair_word_integral (fun _ : I→Bool=>(1:ℝ))
    simp [c]
  simp only [literal_fair_word_integral,smul_eq_mul]
  change (∑ a : I→Bool,c*|g a|)≤Real.sqrt (∑ a : I→Bool,c*(g a)^2)
  have h : (∑ a : I→Bool,c*|g a|)^2≤
      (∑ a : I→Bool,c)*(∑ a : I→Bool,c*(g a)^2) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro _ _; exact c0
    · intro a _; exact mul_nonneg c0 (sq_nonneg _)
    · intro a _
      rw [mul_pow,sq_abs]
      exact le_of_eq (by ring)
  rw [total,one_mul] at h
  exact (Real.le_sqrt (sum_nonneg fun a _=>mul_nonneg c0 (abs_nonneg _))
    (sum_nonneg fun a _=>mul_nonneg c0 (sq_nonneg _))).mpr h

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
open scoped ENNReal in
theorem actual_characteristic_same_word_l2_bound {I : Type*} [Fintype I]
    (F G : (I → Bool) → ℝ) (u : ℝ) :
    ‖charFun ((literalFairWordMeasure I).map F) u-charFun ((literalFairWordMeasure I).map G) u‖≤
      |u| *Real.sqrt (∫ a,(F a-G a)^2 ∂literalFairWordMeasure I) := by
  let μ := literalFairWordMeasure I
  let f (a : I→Bool) := Complex.exp ((u:ℂ)*(F a:ℂ)*Complex.I)
  let g (a : I→Bool) := Complex.exp ((u:ℂ)*(G a:ℂ)*Complex.I)
  have int (H : (I→Bool)→ℂ) : Integrable H μ := by
    rw [←integrableOn_univ]
    exact IntegrableOn.of_finite Set.finite_univ
  have inte (H : (I→Bool)→ℝ) : Integrable H μ := by
    rw [←integrableOn_univ]
    exact IntegrableOn.of_finite Set.finite_univ
  rw [charFun_apply_real,charFun_apply_real,
    integral_map (measurable_of_finite F).aemeasurable (by fun_prop),
    integral_map (measurable_of_finite G).aemeasurable (by fun_prop)]
  change ‖(∫ a,f a ∂μ)-(∫ a,g a ∂μ)‖≤_
  rw [←integral_sub (int f) (int g)]
  calc
    _≤∫ a,‖f a-g a‖ ∂μ := norm_integral_le_integral_norm _
    _≤∫ a,|u| *|F a-G a| ∂μ :=
      integral_mono (inte _) (inte _) (fun a=>complex_phase_difference_le u (F a) (G a))
    _=|u| *(∫ a,|F a-G a| ∂μ) := integral_const_mul _ _
    _≤_ := mul_le_mul_of_nonneg_left (fair_real_abs_mean_le_sqrt _) (abs_nonneg _)

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
open scoped ENNReal in
/-- Characteristic function of the fair vertical current divided by the torus side length. -/
def normalizedCurrentChar (L : ℕ) (u : ℝ) : ℂ :=
  if h : L=0 then 1 else
    letI : NeZero L := ⟨h⟩
    charFun ((literalFairWordMeasure (Site L)).map
      (fun a=>verticalCurrent (C183Screened.curryMarks a)/(L:ℝ))) u

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
open scoped ENNReal in
/-- Characteristic function of the kept plaquette sum divided by the torus side length. -/
def keptNormalizedChar (L b : ℕ) (u : ℝ) : ℂ :=
  if h : L=0 then 1 else
    letI : NeZero L := ⟨h⟩
    charFun
      ((literalFairWordMeasure (Site L)).map (fun a=>cubicSubsetSum (keptOrigins L b) a/(L:ℝ))) u

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
open scoped ENNReal in
theorem native_seam_characteristic_error_bound {L : ℕ} (L3 : 3 ≤ L) (b : ℕ) (u : ℝ) :
    ‖normalizedCurrentChar L u-keptNormalizedChar L b u‖≤
      |u| *Real.sqrt (seamRelativeVariance L b) := by
  have L0 : L≠0 := by omega
  let : NeZero L := ⟨L0⟩
  rw [normalizedCurrentChar,keptNormalizedChar,dite_eq_right L0,dite_eq_right L0]
  apply (actual_characteristic_same_word_l2_bound _ _ _).trans
  have q (a : Site L→Bool) :
      verticalCurrent (C183Screened.curryMarks a)/(L:ℝ)-cubicSubsetSum (keptOrigins L b) a/(L:ℝ)=
      (verticalCurrent (C183Screened.curryMarks a)-cubicSubsetSum (keptOrigins L b) a)/(L:ℝ) :=
    (sub_div _ _ _).symm
  simp_rw [q,←actual_grid_fairMean_is_integral,normalized_native_seam_second_moment_exact L3]
  rfl

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
open scoped ENNReal in
theorem native_kept_frozen_characteristic_error_bound {L b : ℕ} (b3 : 3 ≤ b) (Lb : b ≤ L) (u : ℝ) :
    ‖keptNormalizedChar L b u-frozenBlockChar L b u‖≤
      |u| *(|((L%b:ℕ):ℝ)|/(L:ℝ))/4 := by
  have L0 : L≠0 := by omega
  let : NeZero L := ⟨L0⟩
  have b0 : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have Lp : 0<(L:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero L0
  have qp : (0:ℝ)<((L/b:ℕ):ℝ) := by exact_mod_cast (Nat.div_pos Lb (show 0<b by omega))
  rw [keptNormalizedChar,frozenBlockChar,dite_eq_right L0,dite_eq_right L0]
  let K := cubicSubsetSum (keptOrigins L b)
  let d := (1/(L:ℝ)-1/((L/b:ℕ):ℝ)/(b:ℝ))
  have q (a : Site L→Bool) :
      K a/(L:ℝ)-(1/((L/b:ℕ):ℝ)/(b:ℝ))*K a=d*K a := by unfold d; ring
  have m : (∫ a,K a^2 ∂literalFairWordMeasure (Site L))=
      (((L/b:ℕ):ℝ)^2*((b-1:ℕ):ℝ)^2)/16 := by
    rw [←actual_grid_fairMean_is_integral,exact_actual_cubic_subset_variance (by omega),
      exact_actual_kept_origin_count]
    push_cast
    rfl
  calc
    _≤|u| *Real.sqrt (∫ a,(d*K a)^2 ∂literalFairWordMeasure (Site L)) := by
      simpa only [q] using actual_characteristic_same_word_l2_bound
        (fun a=>K a/(L:ℝ)) (fun a=>(1/((L/b:ℕ):ℝ)/(b:ℝ))*K a) u
    _=|u| *(|d| *(((L/b:ℕ):ℝ)*((b-1:ℕ):ℝ))/4) := by
      simp_rw [mul_pow]
      rw [integral_const_mul,m]
      have eq : d^2*(((L/b:ℕ):ℝ)^2*((b-1:ℕ):ℝ)^2/16)=
          (|d| *(((L/b:ℕ):ℝ)*((b-1:ℕ):ℝ))/4)^2 := by simp only [div_pow,mul_pow,sq_abs]; ring
      rw [eq,Real.sqrt_sq (by positivity)]
    _≤_ := by
      have rem : (b:ℝ)*((L/b:ℕ):ℝ)+((L%b:ℕ):ℝ)=L := by exact_mod_cast Nat.div_add_mod L b
      have de : d= -((L%b:ℕ):ℝ)/((L:ℝ)*((L/b:ℕ):ℝ)*(b:ℝ)) := by
        unfold d
        field_simp [Lp.ne',qp.ne',b0.ne']
        nlinarith only [rem]
      rw [de,abs_div,abs_neg,abs_of_pos (by positivity : 0<(L:ℝ)*((L/b:ℕ):ℝ)*(b:ℝ))]
      have le : ((b-1:ℕ):ℝ)≤b := by exact_mod_cast Nat.sub_le b 1
      calc
        _≤|u| *(|((L%b:ℕ):ℝ)|/((L:ℝ)*((L/b:ℕ):ℝ)*(b:ℝ))*(((L/b:ℕ):ℝ)*(b:ℝ))/4) := by gcongr
        _=_ := by field_simp [Lp.ne',qp.ne',b0.ne']

end
end C183Blocks
