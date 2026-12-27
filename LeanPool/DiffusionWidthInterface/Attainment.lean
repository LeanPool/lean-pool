/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DiffusionWidthInterface.Basic
public import LeanPool.DiffusionWidthInterface.Evolution
public import LeanPool.DiffusionWidthInterface.Interval

/-! # Diffusion width interface: attainment

Fractional excess attains every tolerance at large
time, the walk crosses every target, exact arrival
is characterized exactly. With a positive time and a target above the known
intercept, the driven coefficient is positive and unique. With a positive
coefficient, the driven time is unique. A nonnegative rational width exists
at fixed coefficient and time exactly when the target offset is a rational square.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known diffusion
relation and the specified dynamics.
No values are assigned and no data is invented.
Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin
is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout;
no root or floating point.
-/

namespace LeanPool.DiffusionWidthInterface

public section

theorem exists_time_frac_lt {a sigma eps : Rat} (ha : 0 < a)
    (he : 0 < eps) :
    ∃ t : Rat, 0 < t ∧ fracExcess a sigma t < eps := by
  refine ⟨(sigma * sigma + 1) / (a * eps), ?_, ?_⟩
  · have h1 : 0 < sigma * sigma + 1 := by
      have h2 := sq_nonneg sigma; grind
    exact div_pos_of_pos_of_pos h1 (Rat.mul_pos ha he)
  · have hne : a ≠ 0 := by grind
    have hene : eps ≠ 0 := by grind
    have hsq : 0 ≤ sigma * sigma := sq_nonneg sigma
    have htpos : 0 < (sigma * sigma + 1) / (a * eps) :=
      div_pos_of_pos_of_pos (by grind) (Rat.mul_pos ha he)
    have hkey : eps * (a * ((sigma * sigma + 1) / (a * eps)))
        = sigma * sigma + 1 := by grind
    unfold fracExcess
    rw [Rat.div_lt_iff (Rat.mul_pos ha htpos)]
    grind

theorem driven_coeff_unique {sigma t y a1 a2 : Rat}
    (ht : 0 < t) (h1 : msd a1 sigma t = y)
    (h2 : msd a2 sigma t = y) : a1 = a2 :=
  msd_eq_coeff (ne_of_pos ht) (by rw [h1, h2])

theorem driven_time_unique {a sigma y t1 t2 : Rat}
    (ha : 0 < a) (h1 : msd a sigma t1 = y)
    (h2 : msd a sigma t2 = y) : t1 = t2 :=
  msd_eq_time (ne_of_pos ha) (by rw [h1, h2])

theorem driven_width_unique {a y t s1 s2 : Rat}
    (h1 : 0 ≤ s1) (h2 : 0 ≤ s2)
    (e1 : msd a s1 t = y) (e2 : msd a s2 t = y) : s1 = s2 :=
  msd_eq_width h1 h2 (by rw [e1, e2])

theorem walk_arrival_iff {a sigma h Y : Rat} (n : Nat) :
    walk a sigma h n = Y
      ↔ (n : Rat) * (a * h) = Y - sigma * sigma := by
  rw [walk_closed]
  constructor <;> intro h <;> grind

theorem walk_no_arrival_below {a sigma h Y : Rat}
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hY : Y < sigma * sigma)
    (n : Nat) : walk a sigma h n ≠ Y := by
  have h1 := walk_ge_intercept (sigma := sigma) ha hh n
  intro heq
  rw [heq] at h1
  grind

/-- Main: tolerance_attainment. -/
theorem tolerance_attainment {a sigma eps Y : Rat} (ha : 0 < a) (he : 0 < eps) (_hs : 0 ≤ sigma) :
    (∃ t : Rat, 0 < t ∧ fracExcess a sigma t < eps) ∧
      (∃ t : Rat, 0 < t ∧ Y < msd a sigma t) ∧
      (∀ t1 t2 : Rat, 0 < t1 → t1 < t2 → 0 < sigma → fracExcess a sigma t2 < fracExcess a sigma t1)
        := by
  refine ⟨exists_time_frac_lt ha he, ?_, fun t1 t2 h1 h hspos =>
    fracExcess_anti_time ha hspos h1 h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((Y - sigma * sigma) / a)
  refine ⟨(n : Rat) + 1, by have hnn := nat_cast_nonneg n; grind, ?_⟩
  have hkey : (Y - sigma * sigma) / a * a < (n : Rat) * a :=
    Rat.mul_lt_mul_of_pos_right hn ha
  rw [Rat.div_mul_cancel (by grind : a ≠ 0)] at hkey
  unfold msd; grind

/-- Main: finite_arrival_obstruction. -/
theorem finite_arrival_obstruction {a sigma h Y : Rat} (ha : 0 < a) (hh : 0 < h) (_hs : 0 < sigma)
    (hY : Y < sigma * sigma) :
    (∀ n : Nat, walk a sigma h n = Y ↔ (n : Rat) * (a * h) = Y - sigma * sigma) ∧
      (∀ n : Nat, walk a sigma h n ≠ Y) ∧
      walk a sigma h 0 = sigma * sigma ∧
      (∀ n : Nat, 0 < n → sigma * sigma < walk a sigma h n) := by
  refine ⟨fun n => walk_arrival_iff n, fun n => walk_no_arrival_below (by grind) (by grind) hY n,
    walk_zero a sigma h, ?_⟩
  intro n hn
  rw [walk_closed]
  have hstep := Rat.mul_pos (nat_cast_pos hn) (Rat.mul_pos ha hh)
  grind

/-- The coefficient and time are recovered directly. Width recovery has a square domain. -/
theorem driven_attainment {a sigma t Y : Rat}
    (ha : 0 < a) (ht : 0 < t) (_hs : 0 ≤ sigma) (hY : sigma * sigma < Y) :
    msd (recoveredCoeff sigma t Y) sigma t = Y ∧
      0 < recoveredCoeff sigma t Y ∧
      msd a sigma (critTime a sigma Y) = Y ∧
      (∀ a1 a2 : Rat, msd a1 sigma t = Y → msd a2 sigma t = Y → a1 = a2) ∧
      (∀ t1 t2 : Rat, msd a sigma t1 = Y → msd a sigma t2 = Y → t1 = t2) ∧
      (∀ s1 s2 : Rat, 0 ≤ s1 → 0 ≤ s2 → msd a s1 t = Y → msd a s2 t = Y → s1 = s2) ∧
      ((∃! width : Rat, 0 ≤ width ∧ msd a width t = Y) ↔ IsSquare (Y - a * t)) := by
  exact ⟨msd_recoveredCoeff ht, recoveredCoeff_pos ht hY, msd_critTime ha,
    fun _ _ e1 e2 => driven_coeff_unique ht e1 e2,
    fun _ _ e1 e2 => driven_time_unique ha e1 e2,
    fun _ _ h1 h2 e1 e2 => driven_width_unique h1 h2 e1 e2,
    readout_target_realizable_iff a t Y⟩

end

end DiffusionWidthInterface

end LeanPool
