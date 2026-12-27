/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.InterfaceAveragedSelection.Interval

/-! # Degeneracy and falsification

No single effective-fitness, ratio, or balance
readout across systems returns width, by explicit
witness pair sharing all three readouts. Kill
criteria are exact: a readout above sharp gives
negative recovered width, a readout at or below
interface fitness is impossible at finite width, a
balance readout above sharp gives negative
recovered width, selection for type one past the
critical width is impossible, a state average
fitness outside the interval between bulk and
interface fitness kills the two-sector averaging
picture for nonnegative densities, and disjoint
recovered intervals exclude a common width with
errors included. Mismatch kills, no refit.
Candidate only, no added numbers, declared inputs
only.
-/

namespace LeanPool.InterfaceAveragedSelection

public section

/-! ## Main declarations -/

theorem degeneracy_obstruction :
    (¬ ∃ f : Rat → Rat, ∀ a b c H sigma : Rat,
      0 < a → 0 < b → 0 ≤ c → 0 < H → 0 ≤ sigma →
      f (effFit a c H sigma) = sigma) ∧
    (¬ ∃ f : Rat → Rat, ∀ a b c H sigma : Rat,
      0 < a → 0 < b → 0 ≤ c → 0 < H → 0 ≤ sigma →
      f (fitRatio a b c H sigma) = sigma) ∧
    (¬ ∃ f : Rat → Rat, ∀ a b c H sigma : Rat,
      0 < a → 0 < b → 0 ≤ c → 0 < H → 0 ≤ sigma →
      f (balanceShare a b c H sigma) = sigma) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have h1 := hf 2 1 0 1 0 (by grind) (by grind) (by grind)
      (by grind) (by grind)
    have h2 := hf 4 1 0 1 1 (by grind) (by grind) (by grind)
      (by grind) (by grind)
    rw [effFit_eq (by grind : (1:Rat) + 0 ≠ 0)] at h1
    rw [effFit_eq (by grind : (1:Rat) + 1 ≠ 0)] at h2
    grind
  · rintro ⟨f, hf⟩
    have h1 := hf 2 1 0 1 0 (by grind) (by grind) (by grind)
      (by grind) (by grind)
    have h2 := hf 4 1 0 1 1 (by grind) (by grind) (by grind)
      (by grind) (by grind)
    unfold fitRatio at h1 h2
    rw [effFit_eq (by grind : (1:Rat) + 0 ≠ 0)] at h1
    rw [effFit_eq (by grind : (1:Rat) + 1 ≠ 0)] at h2
    grind
  · rintro ⟨f, hf⟩
    have h1 := hf 2 1 0 1 0 (by grind) (by grind) (by grind)
      (by grind) (by grind)
    have h2 := hf 4 1 0 1 1 (by grind) (by grind) (by grind)
      (by grind) (by grind)
    unfold balanceShare at h1 h2
    rw [effFit_eq (by grind : (1:Rat) + 0 ≠ 0)] at h1
    rw [effFit_eq (by grind : (1:Rat) + 1 ≠ 0)] at h2
    grind

theorem falsification_kill_criteria :
    ∀ {a a1 a2 b c H sigma r q p u v lo1 hi1 lo2 hi2 : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hca : c < a) (_hcb : c < b) (_hH : 0 < H)
    (_hs : 0 ≤ sigma),
    (c < r → a < r → recSigma a c H r < 0) ∧
    (r ≤ c → effFit a c H sigma ≠ r) ∧
    (a / b < q → c / b < q → recSigmaRatio a b c H q < 0) ∧
    (sharpBalance a b < p → c / (c + b) < p →
      recSigmaBalance a b c H p < 0) ∧
    (critSigma a b c H < sigma →
      ¬ b < effFit a c H sigma ∧
      fitRatio a b c H sigma < 1 ∧
      balanceShare a b c H sigma < 1 / 2) ∧
    (0 ≤ u → 0 ≤ v → 0 < H * u + sigma * v →
      min a c ≤ avgFitnessState H sigma a c u v ∧
      avgFitnessState H sigma a c u v ≤ max a c) ∧
    (c < a1 → c < a2 → c < lo1 → c < lo2 →
      lo1 ≤ effFit a1 c H sigma → effFit a1 c H sigma ≤ hi1 →
      lo2 ≤ effFit a2 c H sigma → effFit a2 c H sigma ≤ hi2 →
      recSigma a1 c H lo1 < max 0 (recSigma a2 c H hi2) →
      False) := by
  intro a a1 a2 b c H sigma r q p u v lo1 hi1 lo2 hi2 ha hb
    hc hca hcb hH hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hr har
    have hh := recSigma_strict_antitone hca hH hca har
    have e : recSigma a c H a = 0 := by
      unfold recSigma; grind
    rw [e] at hh; exact hh
  · intro hr heq
    have hgt := effFit_gt_interface hca hH hs
    grind
  · intro hq hqc
    unfold recSigmaRatio
    rw [div_lt_iff_of_pos (by
      rw [div_lt_iff_of_pos hb] at hqc; grind :
      (0:Rat) < b * q - c)]
    have h1 : b * q > a := by
      rw [div_lt_iff_of_pos hb] at hq; grind
    have h2 : (0:Rat) < H * (b * q - a) :=
      Rat.mul_pos hH (by grind)
    grind
  · intro hp hpc
    unfold recSigmaBalance
    have hden : (0:Rat) < b * p - c * (1 - p) := by
      rw [div_lt_iff_of_pos (by grind : (0:Rat) < c + b)]
        at hpc
      grind
    rw [div_lt_iff_of_pos hden]
    unfold sharpBalance at hp
    rw [div_lt_iff_of_pos (by grind : (0:Rat) < a + b)] at hp
    have hppos : (0:Rat) < p := by
      have h1 : (0:Rat) ≤ c / (c + b) :=
        div_nonneg_of_nonneg hc (by grind)
      grind
    have h2 : (0:Rat) < H * (b * p - a * (1 - p)) := by
      apply Rat.mul_pos hH
      grind
    grind
  · intro hcrit
    exact ⟨by
      have := (eff_lt_rival_iff hcb hH hs).mpr hcrit; grind,
      (ratio_lt_one_iff hb hcb hH hs).mpr hcrit,
      (balance_lt_half_iff ha hb hc hcb hH hs).mpr hcrit⟩
  · intro hu hv hP
    exact avg_state_between_min_max (by grind) hs hu hv hP
  · intro hca1 hca2 hlo1 hlo2 ha1 hb1 ha2 hb2 hdisj
    have b1 := interval_bounds_of_readout hca1 hH hs hlo1
      ha1 hb1
    have b2 := interval_bounds_of_readout hca2 hH hs hlo2
      ha2 hb2
    grind

/-- Capstone conjunction, stated as such: the
derived width law flips selection at the exact
critical width while the pinned ratio and balance
relation holds, above-sharp and out-of-interval
readouts kill, and no single readout returns width.
Candidate only. -/
theorem capstone_interface_averaged_selection :
    ∀ {a b c H sigma : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hcb : c < b) (_hab : b < a) (_hH : 0 < H)
    (_hs : critSigma a b c H < sigma),
    effFit a c H sigma
        = (H * a + sigma * c) / (H + sigma) ∧
    effFit a c H sigma < b ∧
    effFit a c H (critSigma a b c H) = b ∧
    fitRatio a b c H (critSigma a b c H) = 1 ∧
    balanceShare a b c H (critSigma a b c H) = 1 / 2 ∧
    fitRatio a b c H sigma
        * (1 - balanceShare a b c H sigma)
      = balanceShare a b c H sigma ∧
    (∀ r : Rat, c < r → a < r → recSigma a c H r < 0) ∧
    (∀ u v : Rat, 0 ≤ u → 0 ≤ v →
      0 < H * u + sigma * v →
      min a c ≤ avgFitnessState H sigma a c u v ∧
      avgFitnessState H sigma a c u v ≤ max a c) ∧
    (¬ ∃ f : Rat → Rat, ∀ a' b' c' H' sigma' : Rat,
      0 < a' → 0 < b' → 0 ≤ c' → 0 < H' → 0 ≤ sigma' →
      f (effFit a' c' H' sigma') = sigma') := by
  intro a b c H sigma ha hb hc hcb hab hH hs
  have hs0 : (0:Rat) ≤ sigma := by
    have hcrit : (0:Rat) < critSigma a b c H :=
      (crit_pos_iff hcb hH).mpr hab
    grind
  have hcritpos : (0:Rat) < critSigma a b c H :=
    (crit_pos_iff hcb hH).mpr hab
  have htot : H + critSigma a b c H ≠ 0 := by grind
  refine ⟨effFit_eq (by grind),
    (eff_lt_rival_iff hcb hH hs0).mpr hs,
    effFit_at_crit (by grind) (by grind) htot,
    fitRatio_at_crit (by grind) (by grind) (by grind) htot,
    balance_at_crit (by grind) (by grind) (by grind) htot,
    ratio_mul_one_sub_balance ha hb hc hH hs0,
    fun r hr har => ?_,
    fun u v hu hv hP =>
      avg_state_between_min_max (by grind) hs0 hu hv hP,
    degeneracy_obstruction.1⟩
  have hh := recSigma_strict_antitone (by grind : c < a) hH
    (by grind : c < a) har
  have e : recSigma a c H a = 0 := by
    unfold recSigma; grind
  rw [e] at hh; exact hh
