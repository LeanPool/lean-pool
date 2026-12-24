/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.GlobalPhaseNoether.Definitions

/-! Work-energy identities for the finite action. -/

@[expose] public section

namespace LeanNoether

open BigOperators
noncomputable section

variable {I : Type}

/-! Algebraic work-energy identities used by the v40.5 balance layer. -/

/-- Advance the velocity by the time step times the acceleration. -/
def velocityStep (h : ℝ) (v a : Coordinate I) : Coordinate I :=
  v + h • a

/-- The kinetic energy after a velocity step minus the initial kinetic energy. -/
def kineticIncrement [Fintype I] (h : ℝ) (v a : Coordinate I) : ℝ :=
  kinetic (velocityStep h v a) - kinetic v

/-- The linear term in velocity and acceleration plus the quadratic term in acceleration
in the kinetic energy increment. -/
def workTerm [Fintype I] (h : ℝ) (v a : Coordinate I) : ℝ :=
  h * dot v a + h ^ 2 * normSq a / 2

theorem velocityStep_apply (h : ℝ) (v a : Coordinate I) (i : I) :
    velocityStep h v a i = v i + h * a i := by
  simp [velocityStep]

theorem normSq_velocityStep [Fintype I] (h : ℝ) (v a : Coordinate I) :
    normSq (velocityStep h v a) =
      normSq v + 2 * h * dot v a + h ^ 2 * normSq a := by
  unfold normSq velocityStep
  rw [dot_add_left, dot_add_right]
  rw [dot_add_right (x := h • a) (y := v) (z := h • a)]
  rw [dot_smul_right, dot_smul_left, dot_smul_right, dot_smul_left]
  rw [dot_comm a v]
  ring

theorem kinetic_increment_eq_work [Fintype I] (h : ℝ) (v a : Coordinate I) :
    kineticIncrement h v a = workTerm h v a := by
  unfold kineticIncrement workTerm kinetic
  rw [normSq_velocityStep]
  ring

theorem kinetic_increment_zero_of_zero_step [Fintype I] (v a : Coordinate I) :
    kineticIncrement 0 v a = 0 := by
  rw [kinetic_increment_eq_work]
  simp [workTerm]

theorem workTerm_zero_of_zero_acceleration [Fintype I] (h : ℝ) (v : Coordinate I) :
    workTerm h v 0 = 0 := by
  simp [workTerm, normSq, dot]

theorem kinetic_increment_nonnegative_of_orthogonal [Fintype I]
    (h : ℝ) (hh : 0 ≤ h) (v a : Coordinate I)
    (horth : 0 ≤ dot v a) :
    kineticIncrement h v a ≥ 0 := by
  rw [kinetic_increment_eq_work]
  unfold workTerm
  have hsq : 0 ≤ normSq a := normSq_nonnegative a
  positivity

/-- The potential at the next position minus the potential at the initial position. -/
def potentialIncrement (U : Coordinate I → ℝ) (q qNext : Coordinate I) : ℝ :=
  U qNext - U q

/-- The residual of the discrete work relation, obtained by adding the step-scaled force
and velocity pairing to the potential increment. -/
def balanceRemainder [Fintype I] (U : Coordinate I → ℝ) (q qNext : Coordinate I)
    (h : ℝ) (v g : Coordinate I) : ℝ :=
  potentialIncrement U q qNext + h * dot g v

theorem balanceRemainder_eq_zero_iff [Fintype I]
    (U : Coordinate I → ℝ) (q qNext v g : Coordinate I) (h : ℝ) :
    balanceRemainder U q qNext h v g = 0 ↔
      U qNext - U q = -h * dot g v := by
  unfold balanceRemainder potentialIncrement
  constructor <;> intro hzero
  · ring_nf at hzero ⊢
    linarith
  · ring_nf at hzero ⊢
    linarith

theorem work_energy_balance [Fintype I]
    (U : Coordinate I → ℝ) (q qNext v a g : Coordinate I) (h : ℝ)
    (ha : a = g) (hU : U qNext - U q = -h * dot g v) :
    kineticIncrement h v a + potentialIncrement U q qNext =
      h ^ 2 * normSq a / 2 := by
  subst a
  rw [kinetic_increment_eq_work]
  unfold workTerm potentialIncrement
  rw [dot_comm v g]
  rw [hU]
  ring

theorem balance_with_remainder [Fintype I]
    (U : Coordinate I → ℝ) (q qNext v a g : Coordinate I) (h : ℝ)
    (ha : a = g) :
    kineticIncrement h v a + potentialIncrement U q qNext =
      h ^ 2 * normSq a / 2 +
        balanceRemainder U q qNext h v g := by
  subst a
  rw [kinetic_increment_eq_work]
  unfold workTerm potentialIncrement balanceRemainder
  rw [dot_comm v g]
  simp only [potentialIncrement]
  ring

theorem centered_energy_defect_is_explicit [Fintype I]
    (U : Coordinate I → ℝ) (q qNext v a g : Coordinate I) (h : ℝ)
    (ha : a = g) :
    kineticIncrement h v a + potentialIncrement U q qNext -
        h ^ 2 * normSq a / 2 =
      balanceRemainder U q qNext h v g := by
  rw [balance_with_remainder U q qNext v a g h ha]
  ring

theorem energy_defect_bound [Fintype I]
    (U : Coordinate I → ℝ) (q qNext v a g : Coordinate I) (h : ℝ)
    (ha : a = g) (r : ℝ) (hr : |balanceRemainder U q qNext h v g| ≤ r) :
    |kineticIncrement h v a + potentialIncrement U q qNext -
        h ^ 2 * normSq a / 2| ≤ r := by
  rw [centered_energy_defect_is_explicit U q qNext v a g h ha]
  exact hr

theorem energy_defect_zero [Fintype I]
    (U : Coordinate I → ℝ) (q qNext v a g : Coordinate I) (h : ℝ)
    (ha : a = g) (hU : U qNext - U q = -h * dot g v) :
    kineticIncrement h v a + potentialIncrement U q qNext =
      h ^ 2 * normSq a / 2 := by
  exact work_energy_balance U q qNext v a g h ha hU

end
end LeanNoether
