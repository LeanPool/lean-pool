/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai, Lean Pool contributors
-/

module

public import LeanPool.PlanetYSpinPerihelion.Evolution
import LeanPool.ScaleBridge.ThreeFront
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Perihelion from two distance samples

The fixed samples use chart factors `1/2` and `-1/2`. The evolving
observation samples the distance chart at two phases obtained by iterating
the orbit. With a known semimajor axis, phase separation makes the
perihelion identifiable even without knowing the initial phase.
-/

namespace LeanPool.PlanetYSpinPerihelion

public section

/-- A pair of model distances at the fixed chart factors `1/2` and `-1/2`. -/
@[expose] def pairedDistance (s : State) : Rat × Rat :=
  (distChart s.semi s.ecc (1 / 2), distChart s.semi s.ecc (-1 / 2))

private theorem distChart_eq_loadModel (s : State) (factor : Rat) :
    distChart s.semi s.ecc factor = ScaleBridge.loadModel (-(s.semi * s.ecc)) s.semi factor := by
  unfold distChart ScaleBridge.loadModel
  ring

private theorem distChart_from_pair (s : State) (factor : Rat) :
    distChart s.semi s.ecc factor =
      ((-1 / 2 - factor) * (pairedDistance s).1 +
        (factor - 1 / 2) * (pairedDistance s).2) / (-1 / 2 - 1 / 2) := by
  have hFactors : (1 / 2 : Rat) ≠ -1 / 2 := by norm_num
  rw [distChart_eq_loadModel,
    ScaleBridge.third_front_prediction hFactors
      (distChart_eq_loadModel s (1 / 2)).symm (distChart_eq_loadModel s (-1 / 2)).symm,
    ScaleBridge.predictedLoad_weights hFactors]
  rfl

private theorem paired_distance_semi (s : State) :
    s.semi = ((pairedDistance s).1 + (pairedDistance s).2) / 2 := by
  have h := distChart_from_pair s 0
  rw [show distChart s.semi s.ecc 0 = s.semi by simp [distChart]] at h
  rw [h]
  ring

private theorem paired_distance_perihelion (s : State) :
    statePeri s = (3 * (pairedDistance s).1 - (pairedDistance s).2) / 2 := by
  have h := distChart_from_pair s 1
  rw [show distChart s.semi s.ecc 1 = statePeri s by simp [distChart, statePeri, perihelion]] at h
  rw [h]
  ring

/-- The average of the two distances is the semimajor axis; the stated
linear combination is the perihelion. -/
theorem paired_distance_reconstruction (s : State) :
    s.semi = ((pairedDistance s).1 + (pairedDistance s).2) / 2 ∧
      statePeri s = (3 * (pairedDistance s).1 - (pairedDistance s).2) / 2 :=
  ⟨paired_distance_semi s, paired_distance_perihelion s⟩

/-- The paired distances reconstruct the semimajor axis and perihelion
even without the three-field readout. For nonzero semimajor axis they
therefore determine the eccentricity as well. -/
theorem paired_distance_identifies_perihelion {s t : State}
    (hSemiNonzero : s.semi ≠ 0) (hDistance : pairedDistance s = pairedDistance t) :
    s.semi = t.semi ∧ s.ecc = t.ecc ∧ statePeri s = statePeri t := by
  have hSemi : s.semi = t.semi := by
    rw [paired_distance_semi s, paired_distance_semi t, hDistance]
  have hPeri : statePeri s = statePeri t := by
    rw [paired_distance_perihelion s, paired_distance_perihelion t, hDistance]
  refine ⟨hSemi, ?_, hPeri⟩
  have hFactor : 1 - s.ecc = 1 - t.ecc := by
    apply mul_left_cancel₀ hSemiNonzero
    simpa only [statePeri, perihelion, ← hSemi] using hPeri
  linarith only [hFactor]

/-- If two orbits agree within the same error budget at both chart
factors, their perihelia differ by at most twice that budget. -/
theorem paired_distance_perihelion_stability {s t : State} {error : Rat}
    (hPositive : |(pairedDistance s).1 - (pairedDistance t).1| ≤ error)
    (hNegative : |(pairedDistance s).2 - (pairedDistance t).2| ≤ error) :
    |statePeri s - statePeri t| ≤ 2 * error := by
  obtain ⟨hPosLower, hPosUpper⟩ := abs_le.mp hPositive
  obtain ⟨hNegLower, hNegUpper⟩ := abs_le.mp hNegative
  rw [paired_distance_perihelion s, paired_distance_perihelion t]
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hPosLower, hNegUpper]
  · linarith only [hPosUpper, hNegLower]

/-- A circular orbit and an orbit of eccentricity one half attain the
factor-two bound, while retaining the semimajor axis of a valid base state. -/
theorem paired_distance_perihelion_stability_sharp (s : State) (hs : Valid s) :
    let t := withEcc s 0
    let u := withEcc s (1 / 2)
    Valid t ∧ Valid u ∧
      |(pairedDistance t).1 - (pairedDistance u).1| = s.semi / 4 ∧
      |(pairedDistance t).2 - (pairedDistance u).2| = s.semi / 4 ∧
      |statePeri t - statePeri u| = s.semi / 2 := by
  refine ⟨valid_withEcc hs (by norm_num) (by norm_num),
    valid_withEcc hs (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  all_goals
    have hSemi := hs.2.1.le
    dsimp only [pairedDistance, distChart, withEcc, statePeri, perihelion, Prod.fst, Prod.snd]
  · rw [abs_of_nonneg (by linarith)]
    ring
  · rw [abs_of_nonpos (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith)]
    ring


/-- Distance chart evaluated at the phase at tick `tick`.
The distance interpretation applies while that phase lies in `[-1, 1]`. -/
@[expose] def orbitDistance (p : Params) (s : State) (tick : Nat) : Rat :=
  let state := evolve p s tick
  distChart state.semi state.ecc state.phase

private theorem orbitDistance_eq (p : Params) (s : State) (tick : Nat) :
    orbitDistance p s tick = distChart s.semi s.ecc (s.phase + (tick : Rat) * p.phaseStep) := by
  simp only [orbitDistance, evolve_semi, evolve_ecc, evolve_phase]

private theorem orbitDistance_sub (p : Params) (s : State) (first last : Nat) :
    orbitDistance p s last - orbitDistance p s first =
      (statePeri s - s.semi) * (((last : Rat) - first) * p.phaseStep) := by
  rw [orbitDistance_eq, orbitDistance_eq]
  unfold statePeri perihelion distChart
  ring

/-- Given the semimajor axis and two distances sampled at distinct orbital
phases, the distance change divided by their phase separation gives
perihelion minus semimajor axis. The initial orbital phase need not be known. -/
theorem orbit_distance_recovers_perihelion (p : Params) (s : State) (first last : Nat)
    (hSeparation : ((last : Rat) - first) * p.phaseStep ≠ 0) :
    statePeri s = s.semi +
      (orbitDistance p s last - orbitDistance p s first) /
        (((last : Rat) - first) * p.phaseStep) := by
  rw [orbitDistance_sub, mul_div_cancel_right₀ _ hSeparation]
  ring

/-- For two orbits with the same known semimajor axis and phase step, two
distance discrepancies of at most `error` bound the perihelion discrepancy
by twice that error divided by the absolute phase separation. -/
theorem orbit_distance_perihelion_stability (p : Params) {s t : State}
    (first last : Nat) {error : Rat}
    (hSeparation : ((last : Rat) - first) * p.phaseStep ≠ 0)
    (hSemi : s.semi = t.semi)
    (hFirst : |orbitDistance p s first - orbitDistance p t first| ≤ error)
    (hLast : |orbitDistance p s last - orbitDistance p t last| ≤ error) :
    |statePeri s - statePeri t| ≤ 2 * error / |((last : Rat) - first) * p.phaseStep| := by
  rw [orbit_distance_recovers_perihelion p s first last hSeparation,
    orbit_distance_recovers_perihelion p t first last hSeparation, hSemi,
    add_sub_add_left_eq_sub, ← sub_div, abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  obtain ⟨hFirstLower, hFirstUpper⟩ := abs_le.mp hFirst
  obtain ⟨hLastLower, hLastUpper⟩ := abs_le.mp hLast
  exact abs_le.mpr ⟨by linarith only [hFirstUpper, hLastLower],
    by linarith only [hFirstLower, hLastUpper]⟩

/-- Within any valid fixed-readout fiber, two sampled distances identify
perihelion for all possible states exactly when the ticks have nonzero phase
separation. With zero separation, a circular orbit and an eccentric orbit
can both pass through the same sampled phase-zero distance. -/
theorem orbit_distance_identifiability_iff (p : Params) (s : State) (hs : Valid s)
    (first last : Nat) :
    (∀ t u : State, Valid t → Valid u → readout t = readout s → readout u = readout s →
      orbitDistance p t first = orbitDistance p u first →
      orbitDistance p t last = orbitDistance p u last → statePeri t = statePeri u) ↔
      ((last : Rat) - first) * p.phaseStep ≠ 0 := by
  constructor
  · intro h hSeparation
    let base := withPhase s (-((first : Rat) * p.phaseStep))
    let t := withEcc base 0
    let u := withEcc base (1 / 2)
    have hv := valid_withPhase hs (-((first : Rat) * p.phaseStep))
    have hFirst : orbitDistance p t first = orbitDistance p u first := by
      rw [orbitDistance_eq, orbitDistance_eq]
      simp [t, u, base, withEcc, withPhase, distChart]
    have hAtLast (w : State) : orbitDistance p w last = orbitDistance p w first := by
      have he := orbitDistance_sub p w first last
      rw [hSeparation, mul_zero, sub_eq_zero] at he
      exact he
    have hLast := (hAtLast t).trans (hFirst.trans (hAtLast u).symm)
    have hPeri := h t u (valid_withEcc hv (by norm_num) (by norm_num))
      (valid_withEcc hv (by norm_num) (by norm_num)) rfl rfl hFirst hLast
    have ha := hs.2.1
    change perihelion s.semi 0 = perihelion s.semi (1 / 2) at hPeri
    unfold perihelion at hPeri
    linarith only [ha, hPeri]
  · intro hSeparation t u _ _ ht hu hFirst hLast
    have hSemi := congrArg Readout.semi (ht.trans hu.symm)
    change t.semi = u.semi at hSemi
    rw [orbit_distance_recovers_perihelion p t first last hSeparation,
      orbit_distance_recovers_perihelion p u first last hSeparation,
      hSemi, hFirst, hLast]

/-- With zero phase step, a circular and a half-eccentric state initialized
at phase zero have the same fixed readout and the same distances at every
tick, though their perihelia differ. -/
theorem stationary_orbit_distance_ambiguity (p : Params) (hStep : p.phaseStep = 0)
    (s : State) (hs : Valid s) :
    ∃ t u : State, Valid t ∧ Valid u ∧ readout t = readout s ∧ readout u = readout s ∧
      (∀ tick, orbitDistance p t tick = orbitDistance p u tick) ∧ statePeri t ≠ statePeri u := by
  let t := withEcc (withPhase s 0) 0
  let u := withEcc (withPhase s 0) (1 / 2)
  have hv := valid_withPhase hs (0 : Rat)
  refine ⟨t, u, valid_withEcc hv (by norm_num) (by norm_num),
    valid_withEcc hv (by norm_num) (by norm_num), rfl, rfl, ?_, ?_⟩
  · intro tick
    rw [orbitDistance_eq, orbitDistance_eq, hStep]
    simp [t, u, withEcc, withPhase, distChart]
  · have ha := hs.2.1
    change perihelion s.semi 0 ≠ perihelion s.semi (1 / 2)
    unfold perihelion
    intro h
    linarith only [ha, h]

end

end LeanPool.PlanetYSpinPerihelion
