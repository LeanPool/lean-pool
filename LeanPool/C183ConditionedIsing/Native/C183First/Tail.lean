/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183First.High

/-! The genuine discarded first occurrences and all repeated occurrences
can be controlled simultaneously, without a global volume-square error. -/

@[expose] public section

namespace C183First
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Compat C183Color in
open C183Dipole C183X C183Screened C183LogLaw C183Gradient C183Reach C183Local C183Exp C183Phase in
theorem actual_high_one_occurrence_odd (β J t : ℝ) (a : Mark L) {R : ℕ} (r : R ≤ L) :
    actualHighOneOccurrence β J t (invert a) r= -actualHighOneOccurrence β J t a r := by
  unfold actualHighOneOccurrence
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro u _
  by_cases p : 8≤(gridCuts u.val).card <;>
    simp [p,actualOneOccurrenceTerm,pocket_theta_complement_odd,Real.sinh_neg]

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Compat C183Color in
open C183Dipole C183X C183Screened C183LogLaw C183Gradient C183Reach C183Local C183Exp C183Phase in
/-- The higher-perimeter fluctuation scale obtained from the one-mark bound. -/
def nativeHighFluctuationScale (β J t : ℝ) (L : ℕ) : ℝ :=
  (L:ℝ)*nativeHighOneMarkScale β J t

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Compat C183Color in
open C183Dipole C183X C183Screened C183LogLaw C183Gradient C183Reach C183Local C183Exp C183Phase in
theorem actual_high_one_occurrence_fair_tail {β J t z : ℝ}
    (t0 : 0 ≤ t) (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (z0 : 0 ≤ z) :
    gridEvent (fun _ : Site L=>fairMark)
      (fun a=>z≤|actualHighOneOccurrence β J t (curryMarks a) r|)≤
      2*Real.exp (-2*z^2/(nativeHighFluctuationScale β J t L)^2) := by
  have small := (scalar_native_row_small_of_le (by norm_num : (0:ℝ)≤5) H).2.1
  rw [zero_sub,←neg_mul] at small
  let F (a : Site L→Bool) := actualHighOneOccurrence β J t (curryMarks a) r
  have cen : gridExpectation (fun _=>fairMark) F=0 := by
    apply fair_grid_odd_mean
    intro a
    exact actual_high_one_occurrence_odd β J t (curryMarks a) r
  have Lp : (0:ℝ)<L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have Mp : 0<nativeHighFluctuationScale β J t L := by
    unfold nativeHighFluctuationScale nativeHighOneMarkScale
    positivity
  have diff (i : Site L) (a : Site L→Bool) :
      |F (Function.update a i true)-F (Function.update a i false)|≤
        nativeHighOneMarkScale β J t := by
    apply actual_large_one_occurrence_one_mark H.1 t0 small r _ _ i
    intro x hx
    simp [curryMarks,Function.update_of_ne hx]
  have h := grid_binary_tail (fun _=>fairMark) F (fun _=>nativeHighOneMarkScale β J t)
    z0 (sq_pos_of_pos Mp) (by
      rw [sum_const,nsmul_eq_mul]
      change (Fintype.card (Site L):ℝ)*_≤_
      rw [grid_card,Nat.cast_pow,nativeHighFluctuationScale,mul_pow]) diff
  rw [cen] at h
  simpa only [sub_zero] using h

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Compat C183Color in
open C183Dipole C183X C183Screened C183LogLaw C183Gradient C183Reach C183Local C183Exp C183Phase in
theorem fair_actual_empty_log_full_quantum_remainder_tail {β J t z w : ℝ}
    (t0 : 0 ≤ t) (L4 : 4 ≤ L) (H : scalarNativeRowSmall β J t 5)
    {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊) (R6 : 6 < R) (z0 : 0 ≤ z) (w0 : 0 ≤ w) :
    gridEvent (fun _ : Site L=>fairMark) (fun a=>z+w≤
      |actualEmptyLogOdds β J t (curryMarks a) r-quantum β J t*verticalCurrent (curryMarks a)|)≤
      2*Real.exp (-2*z^2/(nativeHighFluctuationScale β J t L)^2)+
        2*Real.exp (-2*w^2/(nativeEmptyFluctuationScale β J t L*nativeMultiRatio β J t)^2) := by
  let P (a : Site L→Bool) := z≤|actualHighOneOccurrence β J t (curryMarks a) r|
  let Q (a : Site L→Bool) :=
    w≤|actualEmptyLogOdds β J t (curryMarks a) r-nativeFirstOccurrenceContrast β J t r a|
  refine (included_grid_events (Q:=fun a=>P a∨Q a) ?_).trans
    ((fair_grid_event_union_le P Q).trans
      (add_le_add (actual_high_one_occurrence_fair_tail t0 H r z0)
        (actual_fair_multi_remainder_tail t0 L4 H r poly w0)))
  intro a h
  by_contra! n
  let D := actualEmptyLogOdds β J t (curryMarks a) r
  let A := nativeFirstOccurrenceContrast β J t r a
  let F := quantum β J t*verticalCurrent (curryMarks a)
  let G := actualHighOneOccurrence β J t (curryMarks a) r
  have lin : A=F+G := exact_original_first_occurrence_decomposition r R6 (by omega) β J t a
  have h1 : |G|<z := lt_of_not_ge n.1
  have h2 : |D-A|<w := lt_of_not_ge n.2
  have tri := abs_add_le G (D-A)
  have e : G+(D-A)=D-F := by rw [lin]; ring
  rw [e] at tri
  exact (not_lt_of_ge h) (tri.trans_lt (by linarith only [h1,h2]))

end
end C183First
