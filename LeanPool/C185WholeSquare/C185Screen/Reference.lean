/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Screen.Reverse

/-!
# Reference-material cost

Bound the change in the replacement law when the reference material changes.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace C185Screen
variable {Ω W V C : Type*} [MeasurableSpace Ω]
/-- Joint output law of the buffer and the omitted letter. -/
def localLaw (P : Measure Ω) (f : Ω → W) (g : Ω → C) := C185Collar.law P (keep f g)
private theorem marg [Fintype V] (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → W) (v : Ω → V)
    (hv : ∀ a, MeasurableSet (fiber v a)) (w : W) :
    (∑ a, C185Collar.law P (keep f v) (w,a)) = P.real (fiber f w) := by
  have h := sum_measureReal_preimage_singleton (μ := P.restrict (fiber f w))
    Finset.univ (f := v) (fun a _ => hv a)
  change (∑ a, (P.restrict (fiber f w)).real (fiber v a)) = _ at h
  simp only [measureReal_restrict_apply (hv _), Finset.coe_univ, preimage_univ,
    measureReal_restrict_apply_univ] at h
  rw [← h]; apply Finset.sum_congr rfl; intro a _
  change P.real (fiber _ _) = _
  apply congrArg (P.real); ext x; simp [keep,fiber,and_comm]
private theorem joint_factor [DecidableEq C] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → W) (g : Ω → C)
    (d : C) (w : W) (a : C) : P.real (fiber f w) * kernel P f g d w a = localLaw P f g (w,a) := by
  have e : fiber (keep f g) (w,a) = fiber g a ∩ fiber f w := by ext x; simp [keep,fiber,and_comm]
  change _ = P.real (fiber _ _); rw [e]
  by_cases h : P.real (fiber f w)=0
  · rw [h, zero_mul]
    exact le_antisymm measureReal_nonneg ((measureReal_mono inter_subset_right).trans_eq h)
  · simp [kernel,h]; field_simp

theorem reference_cost [Finite W] [Finite V] [Finite C] [DecidableEq C]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω → W) (v : Ω → V) (g : Ω → C) (hv : ∀ b, MeasurableSet (fiber v b))
    (hg : ∀ a, MeasurableSet (fiber g a)) (d : C) :
    C185Poisson.tv
      (fun y : (W × V) × C => C185Collar.law Q (keep f v) y.1 * kernel Q f g d y.1.1 y.2)
      (fun y => C185Collar.law Q (keep f v) y.1 * kernel P f g d y.1.1 y.2) ≤
      2 * C185Poisson.tv (localLaw Q f g) (localLaw P f g) := by
  classical
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite C
  let k := kernel P f g d
  let l := kernel Q f g d
  let q := fun w => Q.real (fiber f w)
  let p := fun w => P.real (fiber f w)
  let u := C185Collar.law Q (keep f v)
  let D := fun w a => |localLaw Q f g (w,a)-localLaw P f g (w,a)|
  have rows : C185Fine.Rows k := kernel_rows P f g hg d
  have e (w a) : q w * |l w a-k w a| ≤ D w a + |q w-p w| * k w a := by
    have hz : 0≤ q w := measureReal_nonneg
    rw [← abs_of_nonneg hz,← abs_mul,abs_of_nonneg hz]
    have eq : q w * (l w a-k w a) =
        (localLaw Q f g (w,a)-localLaw P f g (w,a)) + (p w-q w)*k w a := by
      rw [← joint_factor Q f g d w a,← joint_factor P f g d w a]; dsimp [q,p,l,k]; ring
    rw [eq]; apply (abs_add_le ..).trans_eq
    simp only [abs_mul,abs_of_nonneg ((rows w).1 a),abs_sub_comm (p w) (q w),D]
  have marginal (w) : |q w-p w| ≤ ∑ a, D w a := by
    change |Q.real _ - P.real _| ≤ _
    rw [← marg Q f g hg w,← marg P f g hg w,← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs ..
  have ew (w) : (∑ a, q w * |l w a-k w a|) ≤ 2 * ∑ a, D w a := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun a _ => e w a
    rw [Finset.sum_add_distrib,← Finset.mul_sum (a := |q w-p w|),(rows w).2,mul_one] at h
    linarith [marginal w]
  have uv (w : W) (b : V) (a : C) : |u (w,b)*l w a-u (w,b)*k w a| = u (w,b)* |l w a-k w a| := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (show 0≤u (w,b) from measureReal_nonneg)]
  have sumw (w : W) : (∑ b, ∑ a, |u (w,b)*l w a-u (w,b)*k w a|) ≤ 2*∑ a, D w a := by
    simp_rw [uv]
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
    have h : (∑ b, u (w,b)) = q w := marg Q f v hv w
    rw [h]; exact ew w
  have total := Finset.sum_le_sum (s := Finset.univ) fun w _ => sumw w
  rw [← Finset.mul_sum] at total
  unfold C185Poisson.tv; simp only [tsum_fintype,Fintype.sum_prod_type] at *
  change (∑ w, ∑ b, ∑ a, |u (w,b)*l w a-u (w,b)*k w a|)/2 ≤ 2*((∑ w, ∑ a, D w a)/2)
  linarith
end C185Screen
