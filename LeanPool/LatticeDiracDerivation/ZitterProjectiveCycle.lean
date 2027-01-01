/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from the MIT-licensed gpartin/LeanDiracDerivation at
commit e9790fb49bdc4075f1af374918e24476be59d853.
Historical proof recovery from current action endpoints.
-/

module

public import LeanPool.LatticeDiracDerivation.Zitterbewegung
public import LeanPool.LatticeDiracDerivation.LorentzSpin

/-! # Projective return of the coherent rest-sector readout

Restores the historical DIRAC-024 endpoint relation using the current
native coherent rest phase and the independently proved cubical rotation
endpoints. The one- and two-cycle relations are identities of states at
particular times, not an equality of generators or an origin of physical
electron spin.
-/

@[expose] public section

namespace LeanDirac.Zitterbewegung

open Complex
noncomputable section

/-- One oscillatory expectation-value cycle, in native time units. -/
def period : ℝ := Real.pi / chi0

theorem mass_times_period : chi0 * period = Real.pi := by
  unfold period
  have h : chi0 ≠ 0 := by norm_num [chi0]
  field_simp [h]

theorem period_pos : 0 < period := by
  exact div_pos Real.pi_pos (by norm_num [chi0])

theorem period_eq_two_pi_over_gap : period = 2 * Real.pi / (2 * chi0) := by
  unfold period
  have h : chi0 ≠ 0 := by norm_num [chi0]
  field_simp [h]

theorem one_cycle_negates (t : ℝ) :
    coherentState (t + period) = fun j => -coherentState t j := by
  have hshift : chi0 * (t + period) = chi0 * t + Real.pi := by
    rw [mul_add, mass_times_period]
  funext j
  fin_cases j <;> apply Complex.ext <;>
    simp [coherentState, positiveBranch, negativeBranch, hshift,
      Real.cos_add, Real.sin_add]

theorem two_cycles_return (t : ℝ) :
    coherentState (t + 2 * period) = coherentState t := by
  rw [show t + 2 * period = (t + period) + period by ring,
    one_cycle_negates, one_cycle_negates]
  funext j
  simp

theorem observables_return (t : ℝ) :
    velocity (t + period) = velocity t ∧
    positionReadout (t + period) = positionReadout t ∧
    cubicalCell4Density (coherentState (t + period)) =
      cubicalCell4Density (coherentState t) := by
  have hshift : 2 * chi0 * (t + period) = 2 * chi0 * t + 2 * Real.pi := by
    calc
      2 * chi0 * (t + period) = 2 * chi0 * t + 2 * (chi0 * period) := by ring
      _ = _ := by rw [mass_times_period]
  constructor
  · rw [velocity_cross_term, velocity_cross_term, hshift]
    simp [Real.cos_add, Real.cos_two_pi, Real.sin_two_pi]
  constructor
  · unfold positionReadout
    rw [hshift]
    simp [Real.sin_add, Real.cos_two_pi, Real.sin_two_pi]
  · rw [density_one, density_one]

theorem half_cycle_not_return :
    velocity (period / 2) ≠ velocity 0 := by
  have hshift : 2 * chi0 * (period / 2) = Real.pi := by
    calc
      2 * chi0 * (period / 2) = chi0 * period := by ring
      _ = _ := mass_times_period
  rw [velocity_cross_term, velocity_cross_term, hshift]
  simp
  have hs : 0 < c19ContinuumSpeed := by
    unfold c19ContinuumSpeed
    positivity
  linarith

theorem both_copy_two_pi_endpoints (axis : Fin 3) (t : ℝ) :
    cubicalContinuousTurn (2 * Real.pi) axis
        (cubicalDiracEmbedMinus (coherentState t)) =
      cubicalDiracEmbedMinus (coherentState (t + period)) ∧
    cubicalContinuousTurn (2 * Real.pi) axis
        (cubicalDiracEmbedPlus (coherentState t)) =
      cubicalDiracEmbedPlus (coherentState (t + period)) := by
  constructor <;> rw [cubical_continuous_turn_two_pi, one_cycle_negates] <;>
    funext j <;> fin_cases j <;>
    simp [cubicalDiracEmbedMinus, cubicalDiracEmbedPlus,
      standardToCubicalMinus, standardToCubicalPlus, cubicalEmbedMinus,
      cubicalEmbedPlus]

theorem both_copy_four_pi_endpoints (axis : Fin 3) (t : ℝ) :
    cubicalContinuousTurn (4 * Real.pi) axis
        (cubicalDiracEmbedMinus (coherentState t)) =
      cubicalDiracEmbedMinus (coherentState (t + 2 * period)) ∧
    cubicalContinuousTurn (4 * Real.pi) axis
        (cubicalDiracEmbedPlus (coherentState t)) =
      cubicalDiracEmbedPlus (coherentState (t + 2 * period)) := by
  constructor <;> rw [cubical_continuous_turn_four_pi, two_cycles_return]

/-- Explicit witness: one cycle is a projective return, not an equal spinor. -/
theorem one_cycle_not_state_return (t : ℝ) :
    coherentState (t + period) ≠ coherentState t := by
  rw [one_cycle_negates]
  intro h
  have hz : coherentState t = fun _ => 0 := by
    funext j
    have hj := congrFun h j
    have hre : (coherentState t j).re = 0 := by
      have := congrArg Complex.re hj
      simp at this
      linarith
    have him : (coherentState t j).im = 0 := by
      have := congrArg Complex.im hj
      simp at this
      linarith
    exact Complex.ext (by simpa using hre) (by simpa using him)
  have hd := density_one t
  rw [hz] at hd
  simp [cubicalCell4Density] at hd

/-- The spatial generator on the two selected rest branches has the same
spin eigenvalue, while the rest Hamiltonian gives opposite energies
(`rest_eigenbranches`). The two projective endpoint returns do not identify
their generators. -/
theorem same_spatial_spin_on_rest_branches (t : ℝ) :
    standardCubicalSpin 0 (positiveBranch t) =
      (fun j => (-1 / 2 : ℂ) * positiveBranch t j) ∧
    standardCubicalSpin 0 (negativeBranch t) =
      (fun j => (-1 / 2 : ℂ) * negativeBranch t j) := by
  constructor <;> funext j <;> fin_cases j <;>
    simp [standardCubicalSpin, standardCubicalPlaneBivector, standardCubicalGamma,
      cubicalStandardAlphaX, cubicalStandardAlphaY, positiveBranch, negativeBranch,
      native_cubical_spin_scale_eq_half] <;>
    ring_nf <;> rw [Complex.I_sq] <;> ring

end
end LeanDirac.Zitterbewegung
