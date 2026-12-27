/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DensitySigmaDesiTriad.Regimes

/-! # Cross-channel prediction, obstruction, kill criteria

Candidate model only. Claims only what Lean proves.
Consensus predicts all three channel readouts
exactly and each readout inverts back to consensus,
so a mismatch in any channel kills the candidate
with no refit. Dropping any one channel moves the
consensus unless that channel already equals the
mean of the other two, and one channel alone cannot
fix consensus. Kill criteria are stated on the
evolved state. No added numbers: load and scale
are declared inputs, sigma is consensus times the
declared scale.
-/

namespace LeanPool.DensitySigmaDesiTriad

public section

/-- Main: at nonnegative consensus and positive
load, consensus predicts the density readout, the
sigma light-loss readout, and the beat period
readout exactly; each readout inverts back to
consensus; sigma is consensus times declared
scale, positive iff consensus is. -/
theorem cross_channel_prediction
    {u H : Rat} {s : Triad} (hu : 0 < u) (hH : 0 < H)
    (hm : 0 ≤ consensus s) :
    widthOfMu (mu (consensus s)) = consensus s
      ∧ widthOfEll u (ell u (consensus s))
        = consensus s
      ∧ ratioOfBeat (beat (consensus s)) = consensus s
      ∧ 0 ≤ mu (consensus s) ∧ mu (consensus s) < 1
      ∧ 0 ≤ ell u (consensus s)
      ∧ ell u (consensus s) < 1
      ∧ 0 < beat (consensus s)
      ∧ beat (consensus s) ≤ 1
      ∧ (0 < consensus s * H ↔ 0 < consensus s)
      ∧ (consensus s * H = 0 ↔ consensus s = 0) := by
  refine ⟨widthOfMu_mu hm, widthOfEll_ell hu hm,
    ratioOfBeat_beat hm, mu_nonneg hm, mu_lt_one hm,
    ell_nonneg hu hm, ell_lt_one hu hm, beat_pos hm,
    beat_le_one hm, ?_, ?_⟩
  · constructor
    · intro h
      by_cases hc : 0 < consensus s
      · exact hc
      · have h1 : consensus s * H ≤ 0 := by
          have h2 := Rat.mul_nonneg
            (show (0 : Rat) ≤ -consensus s by grind)
            (show (0 : Rat) ≤ H by grind)
          grind
        grind
    · intro h
      exact Rat.mul_pos h hH
  · constructor
    · intro h
      rcases Rat.mul_eq_zero.mp h with hc | hc
      · exact hc
      · grind
    · intro h
      rw [h]
      grind

theorem consensus_drop_thd {s : Triad} :
    consensus s = (s.1 + s.2.1) / 2
      ↔ s.2.2 = (s.1 + s.2.1) / 2 := by
  unfold consensus
  constructor <;> intro h <;> grind

theorem consensus_drop_fst {s : Triad} :
    consensus s = (s.2.1 + s.2.2) / 2
      ↔ s.1 = (s.2.1 + s.2.2) / 2 := by
  unfold consensus
  constructor <;> intro h <;> grind

theorem consensus_drop_snd {s : Triad} :
    consensus s = (s.1 + s.2.2) / 2
      ↔ s.2.1 = (s.1 + s.2.2) / 2 := by
  unfold consensus
  constructor <;> intro h <;> grind

/-- Main: dropping any one channel leaves consensus
unchanged iff the dropped channel already equals
the mean of the other two; and one channel alone
cannot fix consensus, since the same density
estimate with different other channels gives
different consensus. The triad is overdetermined:
all three channels carry the result. -/
theorem drop_one_obstruction (s : Triad) :
    (consensus s = (s.1 + s.2.1) / 2
        ↔ s.2.2 = (s.1 + s.2.1) / 2)
      ∧ (consensus s = (s.2.1 + s.2.2) / 2
        ↔ s.1 = (s.2.1 + s.2.2) / 2)
      ∧ (consensus s = (s.1 + s.2.2) / 2
        ↔ s.2.1 = (s.1 + s.2.2) / 2)
      ∧ (∀ x y z w : Rat, y ≠ w
        → consensus (x, y, z) ≠ consensus (x, w, z))
      ∧ (∀ x y z w : Rat, z ≠ w
        → consensus (x, y, z) ≠ consensus (x, y, w)) := by
  refine ⟨consensus_drop_thd, consensus_drop_fst,
    consensus_drop_snd, ?_, ?_⟩
  · intro x y z w hyw hcon
    unfold consensus at hcon
    exact hyw (by grind)
  · intro x y z w hzw hcon
    unfold consensus at hcon
    exact hzw (by grind)

/-- Main: kill criteria on the evolved state. In
the stable regime variance strictly drops off
agreement, consensus never moves, no deviation
flips sign at or below critical gain, finite
arrival off agreement needs critical gain, and a
readout mismatch at consensus is impossible: each
channel readout of the evolved consensus inverts
to the original consensus. Any observed violation
kills the candidate, no refit. -/
theorem falsification_kill_criteria
    {g u : Rat} {s : Triad} (hu : 0 < u)
    (hg0 : 0 < g) (hg1 : g < 2 / 3)
    (hm : 0 ≤ consensus s) (n : Nat) :
    (¬ (s.1 = s.2.1 ∧ s.2.1 = s.2.2)
        → variance (step g s) < variance s)
      ∧ consensus (evolve g s n) = consensus s
      ∧ (g ≤ 1 / 3
        → 0 ≤ factor g
          ∧ ((evolve g s n).1 - consensus s)
              * (s.1 - consensus s) ≥ 0)
      ∧ (((evolve g s n).1 = consensus s
            ∧ (evolve g s n).2.1 = consensus s
            ∧ (evolve g s n).2.2 = consensus s)
          ∧ ¬ (s.1 = s.2.1 ∧ s.2.1 = s.2.2)
        → g = 1 / 3 ∧ n ≠ 0)
      ∧ widthOfMu (mu (consensus (evolve g s n)))
        = consensus s
      ∧ widthOfEll u (ell u (consensus (evolve g s n)))
        = consensus s
      ∧ ratioOfBeat (beat (consensus (evolve g s n)))
        = consensus s := by
  refine ⟨?_, consensus_evolve g s n, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro hdis
    rw [variance_step]
    have hv : 0 < variance s := variance_pos hdis
    have hf : factor g * factor g < 1 := by
      by_cases hc : factor g = 0
      · rw [hc]; grind
      · have habs := factor_abs_lt_one hg0 hg1
        have hpos : 0 < absR (factor g) := absR_pos hc
        have ha := (Rat.mul_lt_mul_right hpos).mpr habs
        have h1 : absR (factor g) * absR (factor g)
            < 1 := by
          have hnn := absR_nonneg (factor g)
          grind
        have h2 : absR (factor g) * absR (factor g)
            = factor g * factor g := by
          rw [← absR_mul]
          exact absR_of_nonneg (sq_nonneg (factor g))
        grind
    have h := (Rat.mul_lt_mul_right hv).mpr hf
    grind
  · intro hg
    have hf : 0 ≤ factor g := by
      unfold factor
      grind
    refine ⟨hf, ?_⟩
    have e1 := evolve_fst_sub_consensus g s n
    rw [e1]
    have hpow : 0 ≤ powR (factor g) n :=
      powR_nonneg hf n
    have hsq := sq_nonneg (s.1 - consensus s)
    have h := Rat.mul_nonneg hpow hsq
    grind
  · intro h
    obtain ⟨harr, hdis⟩ := h
    have hiff := finite_arrival_characterization
      (g := g) (s := s) (n := n)
    rcases hiff.mp harr with hagree | hcrit
    · exact absurd hagree hdis
    · exact hcrit
  · rw [consensus_evolve]
    exact widthOfMu_mu hm
  · rw [consensus_evolve]
    exact widthOfEll_ell hu hm
  · rw [consensus_evolve]
    exact ratioOfBeat_beat hm

/-- Main capstone: mutual motion of all three
channels, exact invariant and deviation evolution,
tolerance attainment at stable gain, variance
dissipation, all three readout predictions at
consensus, drop-one obstruction, and positive
sigma at positive consensus and scale. Candidate
only. -/
theorem capstone_density_sigma_desi_triad
    {g u H : Rat} {s : Triad} (hu : 0 < u)
    (hH : 0 < H) (hg0 : 0 < g) (hg1 : g < 2 / 3)
    (hm : 0 < consensus s) {eps : Rat}
    (heps : 0 < eps) (n : Nat) :
    (step g s).1 - s.1
        = 3 * g * (consensus s - s.1)
      ∧ (step g s).2.1 - s.2.1
        = 3 * g * (consensus s - s.2.1)
      ∧ (step g s).2.2 - s.2.2
        = 3 * g * (consensus s - s.2.2)
      ∧ consensus (evolve g s n) = consensus s
      ∧ (evolve g s n).1
        = consensus s
          + powR (factor g) n * (s.1 - consensus s)
      ∧ variance (evolve g s n)
        = powR (factor g * factor g) n * variance s
      ∧ (∃ k : Nat,
          absR ((evolve g s k).1 - consensus s) < eps
          ∧ absR ((evolve g s k).2.1 - consensus s)
            < eps
          ∧ absR ((evolve g s k).2.2 - consensus s)
            < eps)
      ∧ widthOfMu (mu (consensus s)) = consensus s
      ∧ widthOfEll u (ell u (consensus s))
        = consensus s
      ∧ ratioOfBeat (beat (consensus s)) = consensus s
      ∧ (consensus s = (s.1 + s.2.1) / 2
        ↔ s.2.2 = (s.1 + s.2.1) / 2)
      ∧ 0 < consensus s * H := by
  have hmut := coupled_step_mutual_effect hg0
    (s := s)
  have hclosed := closed_form_evolution g s n
  have hvar := variance_dissipation g s n
  have hatt := consensus_attainment hg0 hg1 s heps
  have hcross := cross_channel_prediction hu hH
    (by grind : (0 : Rat) ≤ consensus s)
  have hdrop := drop_one_obstruction s
  refine ⟨hmut.1, hmut.2.1, hmut.2.2.1,
    consensus_evolve g s n, hclosed.1, hvar.2.1,
    hatt.2, hcross.1, hcross.2.1, hcross.2.2.1,
    hdrop.1, Rat.mul_pos hm hH⟩

end

end LeanPool.DensitySigmaDesiTriad
