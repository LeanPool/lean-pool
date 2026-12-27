/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DensitySigmaDesiTriad.Attainment

/-! # Critical, unstable, and dropout regimes

Candidate model only. Claims only what Lean proves.
Gain one third is critical: consensus in one step.
Above one third every nonzero deviation flips sign.
Gain two thirds preserves deviation magnitude and
variance. Above two thirds variance grows strictly
whenever the channels disagree. During beat-channel
dropout the remaining pair retains its own mean.
It approaches this mean for gains strictly between
zero and one. The frozen estimate is absent from the
two active updates and becomes observable when the
full step resumes at positive gain.
-/

namespace LeanPool.DensitySigmaDesiTriad

public section

/-- Main: critical gain reaches consensus in one
step; above critical every nonzero deviation flips
sign; gain two thirds preserves variance; above
two thirds variance grows strictly off agreement. -/
theorem critical_and_unstable_regimes
    {g : Rat} {s : Triad} :
    (g = 1 / 3
      → (step g s).1 = consensus s
        ∧ (step g s).2.1 = consensus s
        ∧ (step g s).2.2 = consensus s)
      ∧ (1 / 3 < g
        → ((s.1 - consensus s) ≠ 0
            → ((step g s).1 - consensus s)
                * (s.1 - consensus s) < 0)
          ∧ ((s.2.1 - consensus s) ≠ 0
            → ((step g s).2.1 - consensus s)
                * (s.2.1 - consensus s) < 0)
          ∧ ((s.2.2 - consensus s) ≠ 0
            → ((step g s).2.2 - consensus s)
                * (s.2.2 - consensus s) < 0))
      ∧ (g = 2 / 3 → variance (step g s) = variance s)
      ∧ (2 / 3 < g
        → ¬ (s.1 = s.2.1 ∧ s.2.1 = s.2.2)
        → variance s < variance (step g s)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hg
    have hf : factor g = 0 := by
      unfold factor
      grind
    have e1 := step_fst_sub_consensus g s
    have e2 := step_snd_sub_consensus g s
    have e3 := step_thd_sub_consensus g s
    rw [hf] at e1 e2 e3
    refine ⟨by grind, by grind, by grind⟩
  · intro hg
    have hf : factor g < 0 := by
      unfold factor
      grind
    have e1 := step_fst_sub_consensus g s
    have e2 := step_snd_sub_consensus g s
    have e3 := step_thd_sub_consensus g s
    refine ⟨?_, ?_, ?_⟩
    · intro hne
      rw [e1]
      have hsq := sq_pos hne
      have h := (Rat.mul_lt_mul_right hsq).mpr hf
      grind
    · intro hne
      rw [e2]
      have hsq := sq_pos hne
      have h := (Rat.mul_lt_mul_right hsq).mpr hf
      grind
    · intro hne
      rw [e3]
      have hsq := sq_pos hne
      have h := (Rat.mul_lt_mul_right hsq).mpr hf
      grind
  · intro hg
    rw [variance_step]
    have hf : factor g = -1 := by
      unfold factor
      grind
    rw [hf]
    grind
  · intro hg hdis
    rw [variance_step]
    have hv : 0 < variance s := variance_pos hdis
    have hf : 1 < factor g * factor g := by
      unfold factor
      have h1 : (1 : Rat) < 3 * g - 1 := by grind
      have h2 : (0 : Rat) < 3 * g - 1 := by grind
      have h3 := (Rat.mul_lt_mul_right h2).mpr h1
      grind
    have h := (Rat.mul_lt_mul_right hv).mpr hf
    grind

/-! ## Dropout: the beat channel stops evolving -/

/-- Dropout step: density and sigma channels keep
pulling toward each other at gain `g`; the beat
channel is frozen. -/
@[expose] def dropoutStep (g : Rat) (s : Triad) :
    Triad :=
  (s.1 + g * (s.2.1 - s.1),
   s.2.1 + g * (s.1 - s.2.1),
   s.2.2)

/-- Iterated dropout evolution. -/
@[expose] def dropoutEvolve (g : Rat) (s : Triad) :
    Nat → Triad
  | 0 => s
  | n + 1 => dropoutStep g (dropoutEvolve g s n)

theorem dropoutEvolve_thd (g : Rat) (s : Triad)
    (n : Nat) :
    (dropoutEvolve g s n).2.2 = s.2.2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (dropoutStep g (dropoutEvolve g s k)).2.2
      = s.2.2
    unfold dropoutStep
    exact ih

theorem dropout_pair_mean (g : Rat) (s : Triad)
    (n : Nat) :
    (dropoutEvolve g s n).1
        + (dropoutEvolve g s n).2.1
      = s.1 + s.2.1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (dropoutStep g (dropoutEvolve g s k)).1
        + (dropoutStep g (dropoutEvolve g s k)).2.1
      = s.1 + s.2.1
    unfold dropoutStep
    grind

theorem dropout_difference (g : Rat) (s : Triad) (n : Nat) :
    (dropoutEvolve g s n).1 - (dropoutEvolve g s n).2.1 =
      powR (1 - 2 * g) n * (s.1 - s.2.1) := by
  have closed : dropoutEvolve g s n = (dropoutStep g)^[n] s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [dropoutEvolve, Function.iterate_succ_apply', ih]
  have move (state : Triad) :
      (dropoutStep g state).1 - (dropoutStep g state).2.1 =
        (1 - 2 * g) * (state.1 - state.2.1) := by
    unfold dropoutStep
    grind
  rw [closed]
  exact iterate_scaled_projection (dropoutStep g) (fun state => state.1 - state.2.1)
    (1 - 2 * g) move s n

theorem dropout_fst_closed (g : Rat) (s : Triad)
    (n : Nat) :
    (dropoutEvolve g s n).1
      = (s.1 + s.2.1) / 2
        + powR (1 - 2 * g) n * ((s.1 - s.2.1) / 2) := by
  have hsum := dropout_pair_mean g s n
  have hdiff := dropout_difference g s n
  grind

theorem dropout_snd_closed (g : Rat) (s : Triad)
    (n : Nat) :
    (dropoutEvolve g s n).2.1
      = (s.1 + s.2.1) / 2
        - powR (1 - 2 * g) n * ((s.1 - s.2.1) / 2) := by
  have hsum := dropout_pair_mean g s n
  have hdiff := dropout_difference g s n
  grind

/-- Main: with the beat channel frozen, it never
moves, the evolving pair keeps its mean, their
difference is multiplied by exactly `1 - 2 * g`
per step with exact closed forms around the pair
mean, and full three-channel agreement at any time
forces the frozen channel to equal the pair mean. -/
theorem dropout_channel_bias
    (g : Rat) (s : Triad) (n : Nat) :
    (dropoutEvolve g s n).2.2 = s.2.2
      ∧ (dropoutEvolve g s n).1
          + (dropoutEvolve g s n).2.1
        = s.1 + s.2.1
      ∧ (dropoutEvolve g s n).1
          - (dropoutEvolve g s n).2.1
        = powR (1 - 2 * g) n * (s.1 - s.2.1)
      ∧ (dropoutEvolve g s n).1
        = (s.1 + s.2.1) / 2
          + powR (1 - 2 * g) n * ((s.1 - s.2.1) / 2)
      ∧ (dropoutEvolve g s n).2.1
        = (s.1 + s.2.1) / 2
          - powR (1 - 2 * g) n * ((s.1 - s.2.1) / 2)
      ∧ ((dropoutEvolve g s n).1
            = (dropoutEvolve g s n).2.2
          ∧ (dropoutEvolve g s n).2.1
            = (dropoutEvolve g s n).2.2
        → s.2.2 = (s.1 + s.2.1) / 2)
      ∧ (s.2.2 ≠ (s.1 + s.2.1) / 2
        → ¬ ((dropoutEvolve g s n).1
              = (dropoutEvolve g s n).2.2
            ∧ (dropoutEvolve g s n).2.1
              = (dropoutEvolve g s n).2.2)) := by
  refine ⟨dropoutEvolve_thd g s n,
    dropout_pair_mean g s n, dropout_difference g s n,
    dropout_fst_closed g s n, dropout_snd_closed g s n,
    ?_, ?_⟩
  · intro h
    obtain ⟨h1, h2⟩ := h
    have hthd := dropoutEvolve_thd g s n
    have hsum := dropout_pair_mean g s n
    grind
  · intro hne hagree
    obtain ⟨h1, h2⟩ := hagree
    have hthd := dropoutEvolve_thd g s n
    have hsum := dropout_pair_mean g s n
    exact hne (by grind)

/-- The density and sigma channels evolve toward their own mean during dropout. -/
@[expose] def dropoutTarget (s : Triad) : Rat := (s.1 + s.2.1) / 2

/-- Dropout keeps the active target fixed. Its offset from the original
three-channel mean is one third of its difference from the frozen estimate. -/
theorem dropout_target_offset (g : Rat) (s : Triad) (n : Nat) :
    dropoutTarget (dropoutEvolve g s n) = dropoutTarget s ∧
      dropoutTarget s - consensus s = (dropoutTarget s - s.2.2) / 3 ∧
      (dropoutTarget s = consensus s ↔ s.2.2 = dropoutTarget s) := by
  have pair := dropout_pair_mean g s n
  unfold dropoutTarget consensus
  grind

/-- For gains strictly between zero and one, both active dropout estimates
get arbitrarily close to the active pair target. -/
theorem dropout_target_attainment {g tolerance : Rat} (lower : 0 < g) (upper : g < 1)
    (s : Triad) (positive : 0 < tolerance) :
    ∃ n : Nat,
      absR ((dropoutEvolve g s n).1 - dropoutTarget s) < tolerance ∧
      absR ((dropoutEvolve g s n).2.1 - dropoutTarget s) < tolerance := by
  let amplitude := absR ((s.1 - s.2.1) / 2)
  have amplitude_nonneg : 0 ≤ amplitude := absR_nonneg _
  have scale_pos : 0 < amplitude + 1 := by grind
  have factor_lt : absR (1 - 2 * g) < 1 := by
    by_cases h : 0 ≤ 1 - 2 * g
    · rw [absR_of_nonneg h]
      grind
    · rw [absR_of_nonpos (by grind)]
      grind
  obtain ⟨n, enough⟩ := powR_tendsto_zero (absR_nonneg _) factor_lt
    (div_pos_of_pos_of_pos positive scale_pos)
  have power_nonneg := powR_nonneg (absR_nonneg (1 - 2 * g)) n
  have bound : powR (absR (1 - 2 * g)) n * amplitude < tolerance := by
    have product := (Rat.lt_div_iff scale_pos).mp enough
    grind
  have first : (dropoutEvolve g s n).1 - dropoutTarget s =
      powR (1 - 2 * g) n * ((s.1 - s.2.1) / 2) := by
    rw [dropout_fst_closed]
    unfold dropoutTarget
    grind
  have second : (dropoutEvolve g s n).2.1 - dropoutTarget s =
      -(powR (1 - 2 * g) n * ((s.1 - s.2.1) / 2)) := by
    rw [dropout_snd_closed]
    unfold dropoutTarget
    grind
  refine ⟨n, ?_, ?_⟩
  · rw [first, absR_mul, absR_powR]
    exact bound
  · rw [second, absR_neg, absR_mul, absR_powR]
    exact bound

/-- A dropout run hides the frozen estimate from both active observations.
After rejoining, its change in the first channel is exactly the gain times
the difference between possible frozen estimates. -/
theorem dropout_observation_gap (g x y z w : Rat) (n : Nat) :
    (dropoutEvolve g (x, y, z) n).1 = (dropoutEvolve g (x, y, w) n).1 ∧
    (dropoutEvolve g (x, y, z) n).2.1 = (dropoutEvolve g (x, y, w) n).2.1 ∧
    (step g (dropoutEvolve g (x, y, z) n)).1 -
      (step g (dropoutEvolve g (x, y, w) n)).1 = g * (z - w) := by
  have first : (dropoutEvolve g (x, y, z) n).1 = (dropoutEvolve g (x, y, w) n).1 := by
    rw [dropout_fst_closed, dropout_fst_closed]
  have second : (dropoutEvolve g (x, y, z) n).2.1 = (dropoutEvolve g (x, y, w) n).2.1 := by
    rw [dropout_snd_closed, dropout_snd_closed]
  refine ⟨first, second, ?_⟩
  unfold step
  rw [first, second, dropoutEvolve_thd, dropoutEvolve_thd]
  grind

/-- The value of the frozen beat estimate computed from the two active
estimates at the end of dropout and the first density estimate on rejoining. -/
@[expose] def recoverFrozenEstimate (g density sigma nextDensity : Rat) : Rat :=
  2 * density - sigma + (nextDensity - density) / g

/-- An admissible dropout step preserves the readout domain. -/
theorem dropout_preserves_nonnegative {g : Rat} (lower : 0 ≤ g) (upper : g ≤ 1)
    {s : Triad} (nonnegative : NonnegativeTriad s) (n : Nat) :
    NonnegativeTriad (dropoutEvolve g s n) := by
  have mix {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + g * (y - x) := by
    have own := Rat.mul_nonneg (show 0 ≤ 1 - g by grind) hx
    have other := Rat.mul_nonneg lower hy
    have combined := Rat.add_nonneg own other
    grind
  induction n with
  | zero => exact nonnegative
  | succ n ih =>
    obtain ⟨first, second, third⟩ := ih
    exact ⟨mix first second, mix second first, third⟩

/-- The density and sigma readouts at the end of dropout and the next density
readout after one full-gain rejoin step recover the frozen beat estimate. This
requires a positive gain in the nonnegative triad domain and a positive load. -/
theorem dropout_rejoin_recovers_beat {g load : Rat} (lower : 0 < g) (upper : g ≤ 1 / 2)
    (load_pos : 0 < load) (s : Triad) (nonnegative : NonnegativeTriad s) (n : Nat) :
    let last := dropoutEvolve g s n
    recoverFrozenEstimate g (widthOfMu (mu last.1)) (widthOfEll load (ell load last.2.1))
      (widthOfMu (mu (step g last).1)) = s.2.2 := by
  let last := dropoutEvolve g s n
  have active : NonnegativeTriad last :=
    dropout_preserves_nonnegative (Rat.le_of_lt lower) (by grind) nonnegative n
  have joined := step_preserves_nonnegative (Rat.le_of_lt lower) upper active
  change recoverFrozenEstimate g (widthOfMu (mu last.1)) (widthOfEll load (ell load last.2.1))
    (widthOfMu (mu (step g last).1)) = s.2.2
  rw [widthOfMu_mu active.1, widthOfEll_ell load_pos active.2.1, widthOfMu_mu joined.1]
  have frozen : last.2.2 = s.2.2 := dropoutEvolve_thd g s n
  unfold recoverFrozenEstimate step
  grind


end

end LeanPool.DensitySigmaDesiTriad
