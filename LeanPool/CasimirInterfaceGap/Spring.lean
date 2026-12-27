/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.CasimirInterfaceGap.Regimes
public import Mathlib.Basic.ExistsUnique
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-! # The threshold for physical spring equilibrium

For positive gap below the rest gap, spring balance is equivalent to the
load-to-stiffness ratio equaling a fifth-degree polynomial in the gap.
The polynomial has one turning point. If that point is a positive gap
the maximum is attained. Otherwise the maximum is at the excluded
zero-gap boundary.
-/

namespace LeanPool.CasimirInterfaceGap

open Set

public section

/-- The load-to-stiffness ratio at a balanced gap. -/
@[expose] def springLoad (rest width gap : ℝ) : ℝ :=
  (rest - gap) * (gap + width) ^ 4

/-- The unconstrained turning point of the load profile on the positive effective-gap domain. -/
@[expose] noncomputable def springTurningGap (rest width : ℝ) : ℝ := (4 * rest - width) / 5

/-- A positive gap below the rest gap at which the spring balances the candidate pressure. -/
@[expose] def springEquilibrium (stiffness rest load width gap : ℝ) : Prop :=
  0 < gap ∧ gap < rest ∧ stiffness * (rest - gap) = load / (gap + width) ^ 4

/-- The real balance predicate uses the same spring and pressure law as the rational model. -/
theorem springEquilibrium_of_rat_iff {c D k d sigma : Rat}
    (hd : 0 < d) (hrest : d < D) :
    springEquilibrium c D k sigma d ↔ netForce c D k d sigma = 0 := by
  have hdReal : (0 : ℝ) < d := by exact_mod_cast hd
  have hrestReal : (d : ℝ) < D := by exact_mod_cast hrest
  rw [springEquilibrium, netForce_balance_iff, and_iff_right hdReal, and_iff_right hrestReal]
  have castPressure : (↑(pressure k d sigma) : ℝ) = k / ((d : ℝ) + sigma) ^ 4 := by
    simp [pressure, pow4, effGap, pow_succ]
  rw [← castPressure]
  exact_mod_cast Iff.rfl

private theorem springEquilibrium_iff_level {c D k sigma d : ℝ} (hc : 0 < c) (hs : 0 ≤ sigma)
    (hd : 0 < d) (hrest : d < D) :
    springEquilibrium c D k sigma d ↔ springLoad D sigma d = k / c := by
  have hgap : 0 < d + sigma := add_pos_of_pos_of_nonneg hd hs
  rw [springEquilibrium, and_iff_right hd, and_iff_right hrest, eq_div_iff (pow_pos hgap _).ne',
    eq_div_iff hc.ne', springLoad]
  constructor <;> intro h <;> linear_combination h

private theorem springLoad_continuous (D sigma : ℝ) : Continuous (springLoad D sigma) :=
  (continuous_const.sub continuous_id).mul ((continuous_id.add continuous_const).pow 4)

private theorem springLoad_deriv (D sigma d : ℝ) :
    deriv (springLoad D sigma) d = (d + sigma) ^ 3 * (4 * D - sigma - 5 * d) := by
  have first : HasDerivAt (fun x : ℝ => D - x) (-1) d := by
    have asSub : (fun x : ℝ => D - x) = (fun _ : ℝ => D) - id := by
      funext x
      simp only [Pi.sub_apply, id_eq]
    rw [asSub]
    simpa only [zero_sub] using (hasDerivAt_const d D).sub (hasDerivAt_id d)
  have second : HasDerivAt (fun x : ℝ => x + sigma) 1 d := (hasDerivAt_id d).add_const sigma
  have asMul : springLoad D sigma = (fun x : ℝ => D - x) * (fun x : ℝ => x + sigma) ^ 4 := by
    funext x
    simp only [springLoad, Pi.mul_apply, Pi.pow_apply]
  rw [asMul, (first.mul (second.pow 4)).deriv]
  norm_num
  ring

private theorem springLoad_increases {D sigma : ℝ} (hs : 0 ≤ sigma) :
    StrictMonoOn (springLoad D sigma) (Icc 0 (springTurningGap D sigma)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (springLoad_continuous D sigma).continuousOn
  intro d hd
  rw [interior_Icc] at hd
  rw [springLoad_deriv]
  have ht := hd.2
  unfold springTurningGap at ht
  exact mul_pos (pow_pos (add_pos_of_pos_of_nonneg hd.1 hs) _) (by linarith only [ht])

private theorem springLoad_decreases {D sigma : ℝ} (hs : 0 ≤ sigma) :
    StrictAntiOn (springLoad D sigma) (Icc (max 0 (springTurningGap D sigma)) D) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) (springLoad_continuous D sigma).continuousOn
  intro d hd
  rw [interior_Icc] at hd
  rw [springLoad_deriv]
  have hzero : 0 < d := lt_of_le_of_lt (le_max_left _ _) hd.1
  have ht : springTurningGap D sigma < d := lt_of_le_of_lt (le_max_right _ _) hd.1
  unfold springTurningGap at ht
  exact mul_neg_of_pos_of_neg (pow_pos (add_pos_of_pos_of_nonneg hzero hs) _)
    (by linarith only [ht])

/-- If the turning gap is positive, the attainable load-to-stiffness ratios extend through
the maximum. Otherwise the zero-gap load is a strict upper bound. -/
theorem spring_equilibrium_exists_iff {c D k sigma : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hk : 0 < k) (hs : 0 ≤ sigma) :
    (∃ d, springEquilibrium c D k sigma d) ↔
      if 0 < springTurningGap D sigma then k / c ≤ springLoad D sigma (springTurningGap D sigma)
      else k / c < springLoad D sigma 0 := by
  let turning := springTurningGap D sigma
  let left := max 0 turning
  have turning_lt_rest : turning < D := by
    dsimp [turning, springTurningGap]
    linarith only [hD, hs]
  have left_lt_rest : left < D := max_lt hD turning_lt_rest
  have positive_load := div_pos hk hc
  have zero_at_rest : springLoad D sigma D = 0 := by simp [springLoad]
  have anti := springLoad_decreases (D := D) hs
  have mono := springLoad_increases (D := D) hs
  change (∃ d, springEquilibrium c D k sigma d) ↔
    if 0 < turning then k / c ≤ springLoad D sigma turning else k / c < springLoad D sigma 0
  constructor
  · rintro ⟨d, hbalance⟩
    have hpositive := hbalance.1
    have hrest := hbalance.2.1
    have level := (springEquilibrium_iff_level hc hs hpositive hrest).mp hbalance
    split
    · rename_i hturn
      have hleft : left = turning := max_eq_right hturn.le
      rw [← level]
      by_cases hbelow : d ≤ turning
      · exact mono.monotoneOn ⟨hpositive.le, hbelow⟩ ⟨hturn.le, le_rfl⟩ hbelow
      · have habove := le_of_not_ge hbelow
        exact anti.antitoneOn ⟨hleft.le, turning_lt_rest.le⟩
          ⟨hleft.trans_le habove, hrest.le⟩ habove
    · rename_i hturn
      have hleft : left = 0 := max_eq_left (le_of_not_gt hturn)
      rw [← level]
      exact anti ⟨hleft.le, hD.le⟩ ⟨hleft.trans_le hpositive.le, hrest.le⟩ hpositive
  · intro bound
    have level_bound : k / c ≤ springLoad D sigma left := by
      by_cases hturn : 0 < turning
      · simpa [hturn, left, max_eq_right hturn.le] using bound
      · have hzero : k / c < springLoad D sigma 0 := by simpa [hturn] using bound
        simpa [left, max_eq_left (le_of_not_gt hturn)] using hzero.le
    have interval : k / c ∈ Icc (springLoad D sigma D) (springLoad D sigma left) :=
      ⟨zero_at_rest.symm ▸ positive_load.le, level_bound⟩
    obtain ⟨d, hd, level⟩ := intermediate_value_Icc' left_lt_rest.le
      (springLoad_continuous D sigma).continuousOn interval
    have hpositive : 0 < d := by
      by_contra! hnonpos
      have hd0 : d = 0 := le_antisymm hnonpos (le_trans (le_max_left _ _) hd.1)
      have hturn : ¬ 0 < turning := by
        rw [hd0] at hd
        exact not_lt_of_ge (le_trans (le_max_right _ _) hd.1)
      have hstrict : k / c < springLoad D sigma 0 := by simpa [hturn] using bound
      rw [hd0] at level
      rw [level] at hstrict
      exact (lt_irrefl _ hstrict)
    have hrest : d < D := by
      by_contra! hnot
      have hdD : d = D := le_antisymm hd.2 hnot
      rw [hdD, zero_at_rest] at level
      exact positive_load.ne' level.symm
    exact ⟨d, (springEquilibrium_iff_level hc hs hpositive hrest).mpr level⟩

/-- At an interior load maximum the turning gap is the unique physical equilibrium. -/
theorem spring_maximum_equilibrium_unique {c D k sigma : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hs : 0 ≤ sigma) (hturn : 0 < springTurningGap D sigma)
    (at_maximum : k / c = springLoad D sigma (springTurningGap D sigma)) :
    ∃! d, springEquilibrium c D k sigma d := by
  let turning := springTurningGap D sigma
  have turning_lt_rest : turning < D := by
    dsimp [turning, springTurningGap]
    linarith only [hD, hs]
  have hleft : max 0 turning = turning := max_eq_right hturn.le
  refine ⟨turning, (springEquilibrium_iff_level hc hs hturn turning_lt_rest).2 at_maximum.symm, ?_⟩
  intro d hbalance
  have hd := hbalance.1
  have hrest := hbalance.2.1
  have level := ((springEquilibrium_iff_level hc hs hd hrest).mp hbalance).trans at_maximum
  rcases lt_trichotomy d turning with hbelow | heq | habove
  · have hless := springLoad_increases hs ⟨hd.le, hbelow.le⟩ ⟨hturn.le, le_rfl⟩ hbelow
    exact (hless.ne level).elim
  · exact heq
  · have hless := springLoad_decreases hs
      ⟨hleft.le, turning_lt_rest.le⟩ ⟨hleft.trans_le habove.le, hrest.le⟩ habove
    exact (hless.ne level).elim

end

end LeanPool.CasimirInterfaceGap
