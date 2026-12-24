/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZQQuantileWords

/-! Actual S2 B family: compensate the empty precursor bin on an earlier
equal-exponential-mass interval. The two mark marginals are derived, not
prescribed. All cuts use the same right-closed convention. -/

@[expose] public section
noncomputable section


namespace A62U12.Family
open A62U12.Mark A62U12.Accuracy Real MeasureTheory Set
/-- Lower parity-pulse boundary `c - log (3/2)`. -/
def lo (c : ℝ) := c-log (3/2)
/-- Upper parity-pulse boundary `c + log 2`. -/
def hi (c : ℝ) := c+log 2
/-- Signed pulse obtained from the three threshold jumps at the lower bound, center and upper
bound. -/
def pulse (c t : ℝ) := above (lo c) t-2*above c t+above (hi c) t
/-- The three cut locations defining the parity pulse. -/
def parityCuts (c : ℝ) : Finset ℝ := {lo c,c,hi c}
/-- Conditional bit weights obtained by adding or subtracting the centered parity pulse. -/
def parityRow (c t : ℝ) (j : ZMod 2) := (1+(if j=0 then 1 else (-1))*pulse c t)/2
theorem pulse_bounds (c t : ℝ) : -1≤pulse c t ∧ pulse c t≤1 := by
  have l : lo c≤c := by unfold lo;linarith only [log_nonneg (show (1:ℝ)≤3/2 by norm_num)]
  have h : c≤hi c := by unfold hi;linarith only [log_nonneg (show (1:ℝ)≤2 by norm_num)]
  unfold pulse above;split_ifs <;> norm_num <;> linarith
theorem parity_row_prob (c t : ℝ) : Prob (parityRow c t) := by
  constructor
  · intro j;unfold parityRow;split <;> linarith only [(pulse_bounds c t).1,(pulse_bounds c t).2]
  · let f : Fin 2 → ℝ := fun j => parityRow c t j
    change (∑ j : Fin 2, f j) = 1
    calc
      (∑ j : Fin 2, f j) = f 0 + f 1 := Fin.sum_univ_two f
      _ = 1 := by
        change parityRow c t 0 + parityRow c t 1 = 1
        simp [parityRow]
        ring
theorem pulse_meas (c : ℝ) : Measurable (pulse c) :=
  ((above_meas _).sub (measurable_const.mul (above_meas _))).add (above_meas _)
theorem parity_row_meas (c : ℝ) (j : ZMod 2) : Measurable (fun t => parityRow c t j) :=
  (measurable_const.add (measurable_const.mul (pulse_meas _))).div_const _
theorem parity_cells (c : ℝ) (j : ZMod 2) : Cells (parityCuts c) (fun t => parityRow c t j) := by
  intro t r e;dsimp only [parityRow,pulse]
  rw [above_same (e (lo c) (by simp [parityCuts])),above_same (e c (by simp [parityCuts])),
    above_same (e (hi c) (by simp [parityCuts]))]
theorem pulse_int (c : ℝ) : IntegrableOn (fun t => age t*pulse c t) (Ioi 0) := by
  have h := ((above_weight (lo c)).sub ((above_weight c).const_mul 2)).add (above_weight (hi c))
  exact h.congr_fun (fun t _ => by dsimp [pulse];ring) measurableSet_Ioi
theorem pulse_balanced (c : ℝ) (hc : log (3 / 2) ≤ c) : marginal (pulse c) = 0 := by
  have h0 : 0 ≤ lo c := sub_nonneg.mpr hc
  have c0 : 0 ≤ c := (log_nonneg (show (1 : ℝ) ≤ 3 / 2 by norm_num)).trans hc
  have h1 : 0 ≤ hi c := add_nonneg c0 (log_nonneg (by norm_num))
  have fac t :
    age t * pulse c t =
      (age t * above (lo c) t - 2 * (age t * above c t)) + age t * above (hi c) t :=
    by unfold pulse; ring
  simp only [marginal, fac]
  have hsub :
    IntegrableOn (fun t => age t * above (lo c) t - 2 * (age t * above c t)) (Ioi 0) :=
    (above_weight (lo c)).sub ((above_weight c).const_mul 2)
  rw [integral_add hsub (above_weight (hi c)),
    integral_sub (above_weight _) ((above_weight c).const_mul 2), integral_const_mul]
  change marginal (above (lo c)) - 2 * marginal (above c) + marginal (above (hi c)) = 0
  rw [above_marginal _ h0, above_marginal _ c0, above_marginal _ h1]
  rw [show -(lo c) = -c + log (3 / 2) by unfold lo; ring,
    show -(hi c) = -c + -log 2 by unfold hi; ring, exp_add, exp_add, exp_neg (log 2),
    exp_log (by norm_num : (0 : ℝ) < 3 / 2), exp_log (by norm_num : (0 : ℝ) < 2)];
  ring
theorem parity_calibration (c : ℝ) (hc : log (3 / 2) ≤ c) (j : ZMod 2) :
    target (parityRow c) j=unif (ZMod 2) := by
  let s : ℝ := if j=0 then 1 else -1
  have eq t : age t*parityRow c t j=(age t+s*(age t*pulse c
    t))/2 := by unfold parityRow;dsimp [s];ring
  simp only [target,marginal,eq]
  rw [integral_div,integral_add age_int ((pulse_int c).const_mul s),integral_const_mul,age_areas.1]
  change (1+s*marginal (pulse c))/2=_
  rw [pulse_balanced c hc];norm_num [unif]
theorem parity_empty_bin (c t : ℝ) (left : c < t) (right : t ≤ hi c) : parityRow c t 0=0 := by
  have l : lo c<t := lt_of_le_of_lt (sub_le_self _ (log_nonneg (by norm_num : (1:ℝ)≤3/2))) left
  norm_num [parityRow,pulse,above,l,left,not_lt.mpr right]
end A62U12.Family
