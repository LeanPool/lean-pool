/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.GlobalPhaseNoether.Energy

/-! Finite-step centered-update defect identities. -/

@[expose] public section

namespace LeanNoether

open BigOperators

variable {I : Type}
noncomputable section

/-! The centered update has a measurable finite-step defect.  This module
does not promote Verlet to exact conservation for a nonlinear potential. -/

/-- The next position in the centered update, using the previous and current positions and the
acceleration at the current position. -/
def centeredPosition (h : ℝ) (old now : Coordinate I)
    (a : Coordinate I) : Coordinate I :=
  2 • now - old + h ^ 2 • a

/-- The displacement from `old` to `now`, scaled by the inverse time step. -/
def centeredVelocity (h : ℝ) (old now : Coordinate I) : Coordinate I :=
  h⁻¹ • (now - old)

/-- The centered step's potential increment plus the linear work term, less the quadratic
acceleration term. -/
def centeredDefect [Fintype I] (U : Coordinate I → ℝ) (h : ℝ)
    (old now : Coordinate I) (a : Coordinate I) : ℝ :=
  potentialIncrement U now (centeredPosition h old now a) +
    h * dot a (centeredVelocity h old now) -
    h ^ 2 * normSq a / 2

theorem centeredPosition_apply (h : ℝ) (old now a : Coordinate I)
    (i : I) :
    centeredPosition h old now a i = 2 * now i - old i + h ^ 2 * a i := by
  simp [centeredPosition, smul_eq_mul]

theorem centeredVelocity_apply (h : ℝ) (old now : Coordinate I)
    (i : I) :
    centeredVelocity h old now i = h⁻¹ * (now i - old i) := by
  simp [centeredVelocity, smul_eq_mul]

theorem centeredVelocity_step (h : ℝ) (hh : h ≠ 0)
    (old now a : Coordinate I) :
    centeredVelocity h now (centeredPosition h old now a) =
      centeredVelocity h old now + h • a := by
  funext i
  simp [centeredVelocity, centeredPosition, smul_eq_mul, sub_eq_add_neg]
  field_simp [hh]
  ring

theorem centeredDefect_eq_energy_difference [Fintype I]
    (U : Coordinate I → ℝ) (h : ℝ) (old now a : Coordinate I) :
    centeredDefect U h old now a =
      potentialIncrement U now (centeredPosition h old now a) +
        h * dot a (centeredVelocity h old now) -
        h ^ 2 * normSq a / 2 := by
  rfl

theorem centeredDefect_zero_iff [Fintype I]
    (U : Coordinate I → ℝ) (h : ℝ) (old now a : Coordinate I) :
    centeredDefect U h old now a = 0 ↔
      potentialIncrement U now (centeredPosition h old now a) +
        h * dot a (centeredVelocity h old now) =
        h ^ 2 * normSq a / 2 :=
  sub_eq_zero

theorem centeredDefect_zero_of_exact_work [Fintype I]
    (U : Coordinate I → ℝ) (h : ℝ) (old now a : Coordinate I)
    (hwork : potentialIncrement U now (centeredPosition h old now a) =
      -h * dot a (centeredVelocity h old now) + h ^ 2 * normSq a / 2) :
    centeredDefect U h old now a = 0 := by
  apply (centeredDefect_zero_iff U h old now a).2
  linarith

theorem centeredDefect_bound [Fintype I]
    (U : Coordinate I → ℝ) (h : ℝ) (old now a : Coordinate I)
    (r : ℝ) (hr : |centeredDefect U h old now a| ≤ r) :
    |centeredDefect U h old now a| ≤ r := hr

/-- The sum of centered defects over the first `N` steps of the state and acceleration sequences. -/
def cumulativeDefect [Fintype I] (U : Coordinate I → ℝ) (h : ℝ)
    (states : ℕ → Coordinate I) (accelerations : ℕ → Coordinate I)
    (N : ℕ) : ℝ :=
  Finset.sum (Finset.range N) (fun n =>
    centeredDefect U h (states n) (states (n + 1)) (accelerations n))

theorem cumulativeDefect_zero [Fintype I] (U : Coordinate I → ℝ) (h : ℝ)
    (states : ℕ → Coordinate I) (accelerations : ℕ → Coordinate I) :
    cumulativeDefect U h states accelerations 0 = 0 := by
  simp [cumulativeDefect]

theorem cumulativeDefect_succ [Fintype I] (U : Coordinate I → ℝ) (h : ℝ)
    (states : ℕ → Coordinate I) (accelerations : ℕ → Coordinate I) (N : ℕ) :
    cumulativeDefect U h states accelerations (N + 1) =
      cumulativeDefect U h states accelerations N +
        centeredDefect U h (states N) (states (N + 1)) (accelerations N) := by
  simp [cumulativeDefect, Finset.sum_range_succ]

theorem cumulativeDefect_abs_le_sum [Fintype I]
    (U : Coordinate I → ℝ) (h : ℝ)
    (states : ℕ → Coordinate I) (accelerations : ℕ → Coordinate I)
    (N : ℕ) :
    |cumulativeDefect U h states accelerations N| ≤
      Finset.sum (Finset.range N) (fun n =>
        |centeredDefect U h (states n) (states (n + 1)) (accelerations n)|) := by
  unfold cumulativeDefect
  exact Finset.abs_sum_le_sum_abs
    (fun n => centeredDefect U h (states n) (states (n + 1)) (accelerations n))
    (Finset.range N)

theorem cumulativeDefect_bound [Fintype I]
    (U : Coordinate I → ℝ) (h : ℝ)
    (states : ℕ → Coordinate I) (accelerations : ℕ → Coordinate I)
    (N : ℕ) (r : ℝ)
    (hr : ∀ n < N,
      |centeredDefect U h (states n) (states (n + 1)) (accelerations n)| ≤ r) :
    |cumulativeDefect U h states accelerations N| ≤ N * r := by
  calc
    |cumulativeDefect U h states accelerations N| ≤
        Finset.sum (Finset.range N) (fun n =>
          |centeredDefect U h (states n) (states (n + 1)) (accelerations n)|) :=
      cumulativeDefect_abs_le_sum U h states accelerations N
    _ ≤ Finset.sum (Finset.range N) (fun _n => r) :=
      Finset.sum_le_sum (fun n hn => hr n (Finset.mem_range.mp hn))
    _ = N * r := by simp

theorem cumulativeDefect_bound_zero [Fintype I]
    (U : Coordinate I → ℝ) (h : ℝ)
    (states : ℕ → Coordinate I) (accelerations : ℕ → Coordinate I)
    (N : ℕ) (hr : ∀ n < N,
      centeredDefect U h (states n) (states (n + 1)) (accelerations n) = 0) :
    cumulativeDefect U h states accelerations N = 0 := by
  unfold cumulativeDefect
  apply Finset.sum_eq_zero
  intro n hn
  exact hr n (Finset.mem_range.mp hn)

end
end LeanNoether
