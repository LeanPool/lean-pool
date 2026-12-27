/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DensitySigmaDesiTriad.Basic

/-! # Coupled triad evolution

Candidate model only. Claims only what Lean proves.
The coupled step moves every channel toward
consensus by exactly `3 * g` times its gap, the
mean is an exact invariant, every deviation is
multiplied by exactly `1 - 3 * g` per step, closed
forms hold at every time, and variance is
multiplied by exactly `(1 - 3 * g)^2` per step.
No added numbers: gain and state are declared
inputs.
-/

namespace LeanPool.DensitySigmaDesiTriad

public section

theorem consensus_evolve (g : Rat) (s : Triad)
    (n : Nat) :
    consensus (evolve g s n) = consensus s := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [evolve_succ, consensus_step, ih]

theorem evolve_fst_sub_consensus (g : Rat)
    (s : Triad) (n : Nat) :
    (evolve g s n).1 - consensus s
      = powR (factor g) n * (s.1 - consensus s) := by
  induction n with
  | zero => grind [evolve, powR]
  | succ k ih =>
    rw [evolve_succ]
    have h1 := step_fst_sub_consensus g (evolve g s k)
    rw [consensus_evolve] at h1
    rw [h1, ih, powR_succ]
    grind

theorem evolve_snd_sub_consensus (g : Rat)
    (s : Triad) (n : Nat) :
    (evolve g s n).2.1 - consensus s
      = powR (factor g) n * (s.2.1 - consensus s) := by
  induction n with
  | zero => grind [evolve, powR]
  | succ k ih =>
    rw [evolve_succ]
    have h1 := step_snd_sub_consensus g (evolve g s k)
    rw [consensus_evolve] at h1
    rw [h1, ih, powR_succ]
    grind

theorem evolve_thd_sub_consensus (g : Rat)
    (s : Triad) (n : Nat) :
    (evolve g s n).2.2 - consensus s
      = powR (factor g) n * (s.2.2 - consensus s) := by
  induction n with
  | zero => grind [evolve, powR]
  | succ k ih =>
    rw [evolve_succ]
    have h1 := step_thd_sub_consensus g (evolve g s k)
    rw [consensus_evolve] at h1
    rw [h1, ih, powR_succ]
    grind

theorem variance_step (g : Rat) (s : Triad) :
    variance (step g s)
      = factor g * factor g * variance s := by
  unfold variance
  rw [consensus_step, step_fst_sub_consensus,
    step_snd_sub_consensus, step_thd_sub_consensus]
  grind

theorem variance_evolve (g : Rat) (s : Triad)
    (n : Nat) :
    variance (evolve g s n)
      = powR (factor g * factor g) n * variance s := by
  induction n with
  | zero => grind [evolve, powR]
  | succ k ih =>
    rw [evolve_succ, variance_step, ih, powR_succ]
    grind

theorem deviation_sum_zero (s : Triad) :
    (s.1 - consensus s) + (s.2.1 - consensus s)
      + (s.2.2 - consensus s) = 0 := by
  unfold consensus
  grind

theorem step_eq_consensus_iff {g : Rat} {s : Triad} :
    (step g s).1 = consensus s
      ∧ (step g s).2.1 = consensus s
      ∧ (step g s).2.2 = consensus s
    ↔ factor g = 0
      ∨ (s.1 = s.2.1 ∧ s.2.1 = s.2.2) := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := h
    by_cases hf : factor g = 0
    · exact Or.inl hf
    · right
      have e1 := step_fst_sub_consensus g s
      have e2 := step_snd_sub_consensus g s
      have e3 := step_thd_sub_consensus g s
      rw [h1] at e1
      rw [h2] at e2
      rw [h3] at e3
      have d1 : s.1 - consensus s = 0 := by
        have : factor g * (s.1 - consensus s) = 0 := by
          grind
        rcases Rat.mul_eq_zero.mp this with hc | hc
        · exact absurd hc hf
        · exact hc
      have d2 : s.2.1 - consensus s = 0 := by
        have : factor g * (s.2.1 - consensus s) = 0 := by
          grind
        rcases Rat.mul_eq_zero.mp this with hc | hc
        · exact absurd hc hf
        · exact hc
      have d3 : s.2.2 - consensus s = 0 := by
        have : factor g * (s.2.2 - consensus s) = 0 := by
          grind
        rcases Rat.mul_eq_zero.mp this with hc | hc
        · exact absurd hc hf
        · exact hc
      constructor <;> grind
  · intro h
    rcases h with hf | hagree
    · have e1 := step_fst_sub_consensus g s
      have e2 := step_snd_sub_consensus g s
      have e3 := step_thd_sub_consensus g s
      rw [hf] at e1 e2 e3
      refine ⟨by grind, by grind, by grind⟩
    · obtain ⟨h1, h2⟩ := hagree
      have hc : consensus s = s.1 := by
        unfold consensus
        grind
      have e1 := step_fst_sub_consensus g s
      have e2 := step_snd_sub_consensus g s
      have e3 := step_thd_sub_consensus g s
      refine ⟨by grind, by grind, by grind⟩

/-- Main: every channel moves toward consensus by
exactly `3 * g` times its gap; at positive gain a
channel is still iff it already sits at consensus,
and if the channels disagree at least two move. -/
theorem coupled_step_mutual_effect
    {g : Rat} {s : Triad} (hg : 0 < g) :
    (step g s).1 - s.1
        = 3 * g * (consensus s - s.1)
      ∧ (step g s).2.1 - s.2.1
        = 3 * g * (consensus s - s.2.1)
      ∧ (step g s).2.2 - s.2.2
        = 3 * g * (consensus s - s.2.2)
      ∧ ((step g s).1 = s.1 ↔ s.1 = consensus s)
      ∧ ((step g s).2.1 = s.2.1 ↔ s.2.1 = consensus s)
      ∧ ((step g s).2.2 = s.2.2 ↔ s.2.2 = consensus s)
      ∧ (¬ (s.1 = s.2.1 ∧ s.2.1 = s.2.2)
        → ((step g s).1 ≠ s.1 ∧ (step g s).2.1 ≠ s.2.1)
          ∨ ((step g s).1 ≠ s.1 ∧ (step g s).2.2 ≠ s.2.2)
          ∨ ((step g s).2.1 ≠ s.2.1
            ∧ (step g s).2.2 ≠ s.2.2)) := by
  have m1 := step_fst_move g s
  have m2 := step_snd_move g s
  have m3 := step_thd_move g s
  refine ⟨m1, m2, m3, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have : 3 * g * (consensus s - s.1) = 0 := by
        grind
      rcases Rat.mul_eq_zero.mp this with hc | hc
      · grind
      · grind
    · intro h
      rw [h] at m1
      grind
  · constructor
    · intro h
      have : 3 * g * (consensus s - s.2.1) = 0 := by
        grind
      rcases Rat.mul_eq_zero.mp this with hc | hc
      · grind
      · grind
    · intro h
      rw [h] at m2
      grind
  · constructor
    · intro h
      have : 3 * g * (consensus s - s.2.2) = 0 := by
        grind
      rcases Rat.mul_eq_zero.mp this with hc | hc
      · grind
      · grind
    · intro h
      rw [h] at m3
      grind
  · intro hdis
    by_cases h1 : s.1 = consensus s
    · by_cases h2 : s.2.1 = consensus s
      · exfalso
        apply hdis
        have hsum := deviation_sum_zero s
        constructor <;> grind
      · right; right
        constructor
        · intro hc
          have : 3 * g * (consensus s - s.2.1) = 0 := by
            grind
          rcases Rat.mul_eq_zero.mp this with hcc | hcc
          · grind
          · exact h2 (by grind)
        · intro hc
          have hsum := deviation_sum_zero s
          have : 3 * g * (consensus s - s.2.2) = 0 := by
            grind
          rcases Rat.mul_eq_zero.mp this with hcc | hcc
          · grind
          · have : s.2.2 = consensus s := by grind
            exact h2 (by grind)
    · by_cases h2 : s.2.1 = consensus s
      · right; left
        constructor
        · intro hc
          have : 3 * g * (consensus s - s.1) = 0 := by
            grind
          rcases Rat.mul_eq_zero.mp this with hcc | hcc
          · grind
          · exact h1 (by grind)
        · intro hc
          have hsum := deviation_sum_zero s
          have : 3 * g * (consensus s - s.2.2) = 0 := by
            grind
          rcases Rat.mul_eq_zero.mp this with hcc | hcc
          · grind
          · have : s.2.2 = consensus s := by grind
            exact h1 (by grind)
      · left
        constructor
        · intro hc
          have : 3 * g * (consensus s - s.1) = 0 := by
            grind
          rcases Rat.mul_eq_zero.mp this with hcc | hcc
          · grind
          · exact h1 (by grind)
        · intro hc
          have : 3 * g * (consensus s - s.2.1) = 0 := by
            grind
          rcases Rat.mul_eq_zero.mp this with hcc | hcc
          · grind
          · exact h2 (by grind)

/-- Main: consensus is an exact invariant of the
evolution and every deviation is multiplied by
exactly `1 - 3 * g` per step. -/
theorem mean_invariant_deviation_evolution
    (g : Rat) (s : Triad) (n : Nat) :
    consensus (evolve g s n) = consensus s
      ∧ (evolve g s (n + 1)).1 - consensus s
        = factor g * ((evolve g s n).1 - consensus s)
      ∧ (evolve g s (n + 1)).2.1 - consensus s
        = factor g * ((evolve g s n).2.1 - consensus s)
      ∧ (evolve g s (n + 1)).2.2 - consensus s
        = factor g * ((evolve g s n).2.2 - consensus s)
      ∧ factor g = 1 - 3 * g := by
  refine ⟨consensus_evolve g s n, ?_, ?_, ?_, rfl⟩
  · rw [evolve_succ]
    have h1 := step_fst_sub_consensus g (evolve g s n)
    rw [consensus_evolve] at h1
    exact h1
  · rw [evolve_succ]
    have h1 := step_snd_sub_consensus g (evolve g s n)
    rw [consensus_evolve] at h1
    exact h1
  · rw [evolve_succ]
    have h1 := step_thd_sub_consensus g (evolve g s n)
    rw [consensus_evolve] at h1
    exact h1

/-- Main: exact closed forms for all three channel
estimates around consensus at every time. -/
theorem closed_form_evolution
    (g : Rat) (s : Triad) (n : Nat) :
    (evolve g s n).1
        = consensus s
          + powR (factor g) n * (s.1 - consensus s)
      ∧ (evolve g s n).2.1
        = consensus s
          + powR (factor g) n * (s.2.1 - consensus s)
      ∧ (evolve g s n).2.2
        = consensus s
          + powR (factor g) n * (s.2.2 - consensus s) := by
  have h1 := evolve_fst_sub_consensus g s n
  have h2 := evolve_snd_sub_consensus g s n
  have h3 := evolve_thd_sub_consensus g s n
  refine ⟨by grind, by grind, by grind⟩

/-- Main: variance is multiplied by exactly
`(1 - 3 * g)^2` per step and by its `n`-th power
squared over `n` steps; variance is the pairwise
disagreement sum over three, nonnegative, and zero
iff all three channels agree. -/
theorem variance_dissipation
    (g : Rat) (s : Triad) (n : Nat) :
    variance (step g s)
        = factor g * factor g * variance s
      ∧ variance (evolve g s n)
        = powR (factor g * factor g) n * variance s
      ∧ variance s
        = ((s.1 - s.2.1) * (s.1 - s.2.1)
          + (s.2.1 - s.2.2) * (s.2.1 - s.2.2)
          + (s.2.2 - s.1) * (s.2.2 - s.1)) / 3
      ∧ 0 ≤ variance s
      ∧ (variance s = 0
        ↔ s.1 = s.2.1 ∧ s.2.1 = s.2.2) := by
  exact ⟨variance_step g s, variance_evolve g s n,
    variance_eq_pairwise s, variance_nonneg s,
    variance_eq_zero⟩

end

end LeanPool.DensitySigmaDesiTriad
