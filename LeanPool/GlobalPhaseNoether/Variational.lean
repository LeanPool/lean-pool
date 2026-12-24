module

public import LeanPool.GlobalPhaseNoether.Energy
public import LeanPool.GlobalPhaseNoether.CenteredDefect

/-! Real-coordinate variational identities for the finite action. -/

@[expose] public section

namespace LeanNoether

open BigOperators

variable {I : Type}
noncomputable section

/-! A small finite-path variational interface.  It records the residuals that
must be discharged before a continuum Noether statement can be attempted. -/

def oneStepAction [Fintype I] (U : Coordinate I → ℝ) (h : ℝ)
    (old now : Coordinate I) : ℝ :=
  kinetic (centeredVelocity h old now) - U now

def oneStepPotentialWork [Fintype I] (U : Coordinate I → ℝ) (h : ℝ)
    (old now a : Coordinate I) : ℝ :=
  potentialIncrement U now (centeredPosition h old now a) +
    h * dot a (centeredVelocity h old now)

def oneStepWorkResidual [Fintype I] (U : Coordinate I → ℝ) (h : ℝ)
    (old now a : Coordinate I) : ℝ :=
  oneStepPotentialWork U h old now a - h ^ 2 * normSq a / 2

theorem oneStepWorkResidual_eq_centeredDefect [Fintype I]
    (U : Coordinate I → ℝ) (h : ℝ) (old now a : Coordinate I) :
    oneStepWorkResidual U h old now a = centeredDefect U h old now a := by
  rfl

theorem oneStepPotentialWork_expanded [Fintype I]
    (U : Coordinate I → ℝ) (h : ℝ) (old now a : Coordinate I) :
    oneStepPotentialWork U h old now a =
      U (centeredPosition h old now a) - U now +
        h * dot a (centeredVelocity h old now) := by
  rfl

theorem oneStepAction_same_state [Fintype I]
    (U : Coordinate I → ℝ) (h : ℝ) (state : Coordinate I) :
    oneStepAction U h state state = kinetic (centeredVelocity h state state) - U state := by
  rfl

theorem centeredVelocity_same_state [Fintype I]
    (h : ℝ) (state : Coordinate I) :
    centeredVelocity h state state = 0 := by
  funext i
  simp [centeredVelocity]

theorem oneStepAction_same_state_reduced [Fintype I]
    (U : Coordinate I → ℝ) (h : ℝ) (state : Coordinate I) :
    oneStepAction U h state state = -U state := by
  rw [oneStepAction_same_state, centeredVelocity_same_state]
  simp [kinetic, normSq, dot]

theorem oneStepPotentialWork_add_acceleration [Fintype I]
    (U : Coordinate I → ℝ) (h : ℝ) (old now a b : Coordinate I) :
    oneStepPotentialWork U h old now (a + b) =
      potentialIncrement U now (centeredPosition h old now (a + b)) +
        h * dot a (centeredVelocity h old now) +
        h * dot b (centeredVelocity h old now) := by
  unfold oneStepPotentialWork
  rw [dot_add_left]
  ring

theorem oneStepWorkResidual_zero_iff [Fintype I]
    (U : Coordinate I → ℝ) (h : ℝ) (old now a : Coordinate I) :
    oneStepWorkResidual U h old now a = 0 ↔
      potentialIncrement U now (centeredPosition h old now a) +
        h * dot a (centeredVelocity h old now) =
        h ^ 2 * normSq a / 2 := by
  unfold oneStepWorkResidual oneStepPotentialWork
  constructor <;> intro hzero <;> linarith

def kineticWorkResidual [Fintype I] (h : ℝ)
    (v a : Coordinate I) : ℝ :=
  kinetic (velocityStep h v a) - kinetic v - h * dot v a

theorem kineticWorkResidual_eq_quadratic [Fintype I]
    (h : ℝ) (v a : Coordinate I) :
    kineticWorkResidual h v a = h ^ 2 * normSq a / 2 := by
  unfold kineticWorkResidual
  change kineticIncrement h v a - h * dot v a = h ^ 2 * normSq a / 2
  rw [kinetic_increment_eq_work]
  unfold workTerm
  ring

theorem kineticWorkResidual_zero_iff [Fintype I]
    (h : ℝ) (v a : Coordinate I) :
    kineticWorkResidual h v a = 0 ↔
      h ^ 2 * normSq a / 2 = 0 := by
  rw [kineticWorkResidual_eq_quadratic]

theorem kineticWorkResidual_zero_of_zero_timestep [Fintype I]
    (v a : Coordinate I) : kineticWorkResidual 0 v a = 0 := by
  rw [kineticWorkResidual_eq_quadratic]
  simp

theorem kineticWorkResidual_zero_of_zero_acceleration [Fintype I]
    (h : ℝ) (v : Coordinate I) : kineticWorkResidual h v 0 = 0 := by
  rw [kineticWorkResidual_eq_quadratic]
  simp [normSq, dot]

def forceWorkResidual [Fintype I] (U : Coordinate I → ℝ)
    (h : ℝ) (q qNext v g : Coordinate I) : ℝ :=
  potentialIncrement U q qNext + h * dot g v

theorem forceWorkResidual_eq_balanceRemainder [Fintype I]
    (U : Coordinate I → ℝ) (h : ℝ) (q qNext v g : Coordinate I) :
    forceWorkResidual U h q qNext v g =
      balanceRemainder U q qNext h v g := by
  rfl

theorem forceWorkResidual_zero_iff [Fintype I]
    (U : Coordinate I → ℝ) (h : ℝ) (q qNext v g : Coordinate I) :
    forceWorkResidual U h q qNext v g = 0 ↔
      U qNext - U q = -h * dot g v := by
  exact balanceRemainder_eq_zero_iff U q qNext v g h

theorem work_energy_residual_decomposition [Fintype I]
    (U : Coordinate I → ℝ) (h : ℝ) (q qNext v a g : Coordinate I)
    (ha : a = g) :
    kineticIncrement h v a + potentialIncrement U q qNext =
      h ^ 2 * normSq a / 2 + forceWorkResidual U h q qNext v g := by
  exact balance_with_remainder U q qNext v a g h ha

theorem work_energy_residual_zero [Fintype I]
    (U : Coordinate I → ℝ) (h : ℝ) (q qNext v a g : Coordinate I)
    (ha : a = g) (hwork : forceWorkResidual U h q qNext v g = 0) :
    kineticIncrement h v a + potentialIncrement U q qNext =
      h ^ 2 * normSq a / 2 := by
  rw [work_energy_residual_decomposition U h q qNext v a g ha, hwork]
  ring

theorem work_energy_residual_bound [Fintype I]
    (U : Coordinate I → ℝ) (h : ℝ) (q qNext v a g : Coordinate I)
    (ha : a = g) (r : ℝ)
    (hr : |forceWorkResidual U h q qNext v g| ≤ r) :
    |kineticIncrement h v a + potentialIncrement U q qNext -
      h ^ 2 * normSq a / 2| ≤ r := by
  rw [centered_energy_defect_is_explicit U q qNext v a g h ha]
  exact hr

def pathAction [Fintype I] (U : Coordinate I → ℝ) (h : ℝ)
    (states : ℕ → Coordinate I) (N : ℕ) : ℝ :=
  Finset.sum (Finset.range N) (fun n =>
    oneStepAction U h (states n) (states (n + 1)))

theorem pathAction_zero [Fintype I] (U : Coordinate I → ℝ) (h : ℝ)
    (states : ℕ → Coordinate I) : pathAction U h states 0 = 0 := by
  simp [pathAction]

theorem pathAction_succ [Fintype I] (U : Coordinate I → ℝ) (h : ℝ)
    (states : ℕ → Coordinate I) (N : ℕ) :
    pathAction U h states (N + 1) = pathAction U h states N +
      oneStepAction U h (states N) (states (N + 1)) := by
  simp [pathAction, Finset.sum_range_succ]

end
end LeanNoether

