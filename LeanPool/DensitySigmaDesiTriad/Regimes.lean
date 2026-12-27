/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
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
whenever the channels disagree. A dropout channel
that stops evolving biases the pair that keeps
evolving: the pair can agree with each other while
missing the frozen channel, and full agreement is
attained only if the frozen channel already equals
the pair mean. No added numbers.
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
    show (dropoutStep g (dropoutEvolve g s k)).2.2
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
    show (dropoutStep g (dropoutEvolve g s k)).1
        + (dropoutStep g (dropoutEvolve g s k)).2.1
      = s.1 + s.2.1
    unfold dropoutStep
    grind

theorem dropout_difference (g : Rat) (s : Triad)
    (n : Nat) :
    (dropoutEvolve g s n).1
        - (dropoutEvolve g s n).2.1
      = powR (1 - 2 * g) n * (s.1 - s.2.1) := by
  induction n with
  | zero => grind [dropoutEvolve, powR]
  | succ k ih =>
    show (dropoutStep g (dropoutEvolve g s k)).1
        - (dropoutStep g (dropoutEvolve g s k)).2.1
      = powR (1 - 2 * g) (k + 1) * (s.1 - s.2.1)
    unfold dropoutStep
    rw [powR_succ]
    have h := ih
    grind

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
forces the frozen channel to equal the pair mean:
dropout biases the consensus the pair can reach. -/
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

end

end LeanPool.DensitySigmaDesiTriad
