/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Phase.Regime

/-! A global fair-disorder law for the actual homogeneous log difference.
The fold is integrated before applying the product-law concentration. -/

@[expose] public section

namespace C183LogLaw
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed in
/-- The scale for fluctuations of empty-sector log odds, equal to the side length times the folded
envelope mass. -/
def nativeEmptyFluctuationScale (β J t : ℝ) (L : ℕ) : ℝ :=
  (L:ℝ)*foldedEnvelopeMass β J t

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed in
theorem native_empty_fluctuation_scale_pos (β J t : ℝ) :
    0<nativeEmptyFluctuationScale β J t L := by
  unfold nativeEmptyFluctuationScale foldedEnvelopeMass
  have e : Real.exp (-(1/28:ℝ))<1 := by
    rw [←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L))
    (mul_pos (positive_screened_amplitude β J t)
      (sq_pos_of_pos (div_pos (by norm_num) (sub_pos.mpr e))))

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed in
theorem actual_empty_log_is_physical_field_sum {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (a : Site L → Bool) :
    actualEmptyLogOdds β J t (curryMarks a) r=∑ x : Site L,nativePressureField β J t r a x := by
  unfold actualEmptyLogOdds nativePressureField localHomogeneousDifference
  rw [sum_sub_distrib,
    actual_real_log_anchor_balance_at_scalar_smallness t0 L4 H r poly _ _
      (constant_spin_long_background true),
    actual_real_log_anchor_balance_at_scalar_smallness t0 L4 H r poly _ _
      (constant_spin_long_background false)]

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed in
theorem actual_empty_log_center_fair {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊) :
    gridExpectation (fun _ : Site L=>fairMark)
      (fun a=>actualEmptyLogOdds β J t (curryMarks a) r)=0 := by
  simp_rw [actual_empty_log_is_physical_field_sum t0 L4 H r poly]
  apply fair_grid_odd_mean
  intro a
  have eq : curryMarks (fun i=> !(a i))=invert (curryMarks a) := rfl
  simp only [nativePressureField,eq,exact_sitewise_homogeneous_odd,sum_neg_distrib]

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed in
theorem actual_empty_log_one_mark_bound {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (i : Site L) (a : Site L → Bool) :
    |actualEmptyLogOdds β J t (curryMarks (Function.update a i true)) r-
      actualEmptyLogOdds β J t (curryMarks (Function.update a i false)) r|≤
        foldedEnvelopeMass β J t := by
  rw [actual_empty_log_is_physical_field_sum t0 L4 H r poly,
    actual_empty_log_is_physical_field_sum t0 L4 H r poly,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun x _=>physical_folded_pressure_influence t0 L4 H r poly i a x)).trans
  rw [translated_sum]
  exact torus_envelope_uniform_mass (positive_screened_amplitude β J t).le (by norm_num)

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed in
theorem actual_fair_empty_log_tail {β J t z : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊) (z0 : 0 ≤ z) :
    gridEvent (fun _ : Site L=>fairMark) (fun a=>z≤|actualEmptyLogOdds β J t (curryMarks a) r|)≤
      2*Real.exp (-2*z^2/(nativeEmptyFluctuationScale β J t L)^2) := by
  have h :=
    grid_binary_tail (fun _ : Site L=>fairMark) (fun a=>actualEmptyLogOdds β J t (curryMarks a) r)
    (fun _=>(foldedEnvelopeMass β J t)) z0
    (sq_pos_of_pos (native_empty_fluctuation_scale_pos (L:=L) β J t)) (by
      rw [sum_const, nsmul_eq_mul]
      change (Fintype.card (Site L):ℝ)*_≤_
      rw [grid_card,Nat.cast_pow,nativeEmptyFluctuationScale,mul_pow])
    (fun i a=>actual_empty_log_one_mark_bound t0 L4 H r poly i a)
  rw [actual_empty_log_center_fair t0 L4 H r poly] at h
  simpa only [sub_zero] using h

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed in
theorem fair_grid_event_union_le (P Q : (Site L → Bool) → Prop) :
    gridEvent (fun _=>fairMark) (fun a=>P a∨Q a)≤
      gridEvent (fun _=>fairMark) P+gridEvent (fun _=>fairMark) Q := by
  unfold gridEvent gridExpectation
  rw [←bitExpect_add]
  apply bitExpect_mono
  intro a
  by_cases p : P (gridWord a) <;> by_cases q : Q (gridWord a) <;> simp [p,q]

end
end C183LogLaw
