/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183BiasStrict.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Native simultaneous cutoff for the strict odds, current and empty
remainder. This is the substantive fixed-interior-bias transfer before
the limiting law is taken. -/

@[expose] public section

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory unitInterval
namespace C183BiasStrict
variable {L : ℕ} [NeZero L]

open scoped Classical in
open C183BiasLimit C183BiasThermal C183BiasLong C183Gradient C183Phase C183Fair in
open C183Dipole C183Cold C183Screened C183Local C183Reach C183Skeleton C183Walls in
/-- The event that the long mass, relative to the sum of the two empty masses, exceeds the bound. -/
def nativeLongBad (β J t : ℝ) (r : ⌈β ^ 2⌉₊ ≤ L) (a : Site L → Bool) : Prop :=
  coldLongError β J t <
    longMass β J t (curryMarks a) ⌈β^2⌉₊ /
      (emptyMass β J t (curryMarks a) r true+emptyMass β J t (curryMarks a) r false)

open scoped Classical in
open C183BiasLimit C183BiasThermal C183BiasLong C183Gradient C183Phase C183Fair in
open C183Dipole C183Cold C183Screened C183Local C183Reach C183Skeleton C183Walls in
theorem native_scale_comp {p : I} (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1)
    (β J t : ℝ) (a : Site L → Bool) :
    currentScale p β J t L * nativeStandardCurrent p a =
      quantum β J t * verticalCurrent (curryMarks a) := by
  have sd := current_std_positive p p0 p1
  have L0 : (0:ℝ)<L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  unfold currentScale nativeStandardCurrent
  field_simp [sd.ne',L0.ne']

open scoped Classical in
open C183BiasLimit C183BiasThermal C183BiasLong C183Gradient C183Phase C183Fair in
open C183Dipole C183Cold C183Screened C183Local C183Reach C183Skeleton C183Walls in
/-- A single probability bound under the original fixed-bias marks for
the deviation of *actual strict Gibbs odds* from a rescaled native
domino current. All three excluded events refer to the same sample. -/
theorem actual_strict_to_native_current_tail {β J t e B z M c : ℝ}
    (b : 1 ≤ β) (t0 : 0 ≤ t) (gap : t < J) (large : 32 / (J - t) ^ 3 ≤ β)
    (L4 : 4 ≤ L) (H : scalarNativeRowSmall β J t 5)
    (r : ⌈β ^ 2⌉₊ ≤ L) (R6 : 6 < ⌈β ^ 2⌉₊) (small : 2 * ⌈β ^ 2⌉₊ < L)
    (p : I) (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1)
    (M0 : 0 < M) (z0 : 0 ≤ z)
    (crit : z * criticalNativeScale β J t L ≤ e)
    (sc : |currentScale p β J t L| ≤ B)
    (approx : |currentScale p β J t L - c| * M ≤ e)
    (wsmall : coldMassError β J t * (1 + Real.exp (B * M + e)) ≤ 1 / 2)
    (werr : 4 * coldMassError β J t * (1 + Real.exp (B * M + e)) ≤ e)
    (hLong : gridEvent (fun _ : Site L=>p) (nativeLongBad β J t r)≤4/(L:ℝ)^3) :
    gridEvent (fun _ : Site L=>p) (fun a=>3*e < |strictOdds β J t a-c*nativeStandardCurrent p a|)≤
      (4/(L:ℝ)^3 + 2*Real.exp (-2*z^2/(combinedCriticalRatio β J t)^2))+(M^2)⁻¹ := by
  let P := nativeLongBad β J t r
  let Q (a : Site L→Bool) :=
    z*criticalNativeScale β J t L≤ |emptyRemainder β J t r a|
  let U (a : Site L→Bool) := M < |nativeStandardCurrent p a|
  have hQ : gridEvent (fun _ : Site L=>p) Q≤
      2*Real.exp (-2*z^2/(combinedCriticalRatio β J t)^2) :=
    actual_bias_empty_critical_remainder_tail p t0 L4 H r le_rfl R6 small z0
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
    have fr : F=S*X+Rem := by
      unfold F Rem emptyRemainder
      rw [scale]
      ring
    have rem : |Rem|≤e := (lt_of_not_ge h.1.2).le.trans crit
    have cur : |X|≤M := le_of_not_gt h.2
    have SBound : |S*X|≤B*M := by
      rw [abs_mul]
      exact mul_le_mul sc cur (abs_nonneg _) (le_trans (abs_nonneg _) sc)
    have win : |F|≤B*M+e := by
      rw [fr]
      exact (abs_add_le _ _).trans (add_le_add SBound rem)
    have ol : |G-F|≤e :=
      (strict_empty_on_cubic_good_word b t0 gap large a r (le_of_not_gt h.1.1) win wsmall).trans
        werr
    have rho : |(S-c)*X|≤e := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left cur (abs_nonneg _)).trans approx
    have tot : |G-c*X|≤3*e := calc
      _=|(G-F)+Rem+(S-c)*X| := by rw [fr]; congr 1; ring
      _≤|(G-F)+Rem|+|(S-c)*X| := abs_add_le _ _
      _≤(|G-F|+|Rem|)+|(S-c)*X| := add_le_add (abs_add_le _ _) le_rfl
      _≤(e+e)+e := add_le_add (add_le_add ol rem) rho
      _=_ := by ring
    exact (not_lt_of_ge tot) bad
  calc
    _≤gridEvent (fun _ : Site L=>p) (fun a=>(P a ∨ Q a) ∨ U a) := included_grid_events subset
    _≤gridEvent (fun _ : Site L=>p) (fun a=>P a ∨ Q a)+gridEvent (fun _ : Site L=>p) U :=
      union_grid_le p _ _
    _≤_ := add_le_add ((union_grid_le p _ _).trans (add_le_add hLong hQ)) hU

end C183BiasStrict
