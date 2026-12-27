/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai, Lean Pool contributors
-/

module

public import LeanPool.PlanetYSpinPerihelion.Evolution
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Perihelion from two prescribed distance samples

The extra observation consists of two distances in the rational chart,
evaluated at the supplied factors `1/2` and `-1/2`. The factors are
independent of the step used to advance orbital phase.
-/

namespace LeanPool.PlanetYSpinPerihelion

public section

/-- A pair of model distances at the fixed chart factors `1/2` and `-1/2`. -/
@[expose] def pairedDistance (s : State) : Rat × Rat :=
  (distChart s.semi s.ecc (1 / 2), distChart s.semi s.ecc (-1 / 2))

private theorem paired_distance_semi (s : State) :
    s.semi = ((pairedDistance s).1 + (pairedDistance s).2) / 2 := by
  unfold pairedDistance distChart
  ring

private theorem paired_distance_perihelion (s : State) :
    statePeri s = (3 * (pairedDistance s).1 - (pairedDistance s).2) / 2 := by
  unfold pairedDistance distChart statePeri perihelion
  ring

/-- The average of the two distances is the semimajor axis; the stated
linear combination is the perihelion. -/
theorem paired_distance_reconstruction (s : State) :
    s.semi = ((pairedDistance s).1 + (pairedDistance s).2) / 2 ∧
      statePeri s = (3 * (pairedDistance s).1 - (pairedDistance s).2) / 2 :=
  ⟨paired_distance_semi s, paired_distance_perihelion s⟩

/-- The paired distances reconstruct the semimajor axis and perihelion
even without the three-field readout. For positive semimajor axis they
therefore determine the eccentricity as well. -/
theorem paired_distance_identifies_perihelion {s t : State}
    (hs : Valid s) (hDistance : pairedDistance s = pairedDistance t) :
    s.semi = t.semi ∧ s.ecc = t.ecc ∧ statePeri s = statePeri t := by
  have hSemi : s.semi = t.semi := by
    rw [paired_distance_semi s, paired_distance_semi t, hDistance]
  have hPeri : statePeri s = statePeri t := by
    rw [paired_distance_perihelion s, paired_distance_perihelion t, hDistance]
  refine ⟨hSemi, ?_, hPeri⟩
  have hFactor : 1 - s.ecc = 1 - t.ecc := by
    apply mul_left_cancel₀ (ne_of_gt hs.2.1)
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

end

end LeanPool.PlanetYSpinPerihelion
