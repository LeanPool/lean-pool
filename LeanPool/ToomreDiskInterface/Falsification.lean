/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.ToomreDiskInterface.Regimes

/-! # Toomre disk interface: falsification

Single readouts do not identify width: peak,
minimum, and squared Toomre parameter each
have symbolic families with equal readout and
different width squared, width sign is
invisible, and one zero-wavenumber readout is
width blind. Exact kill criteria and capstone
close the package. Mismatch kills, no refit.
Candidate model only; declared inputs only.
-/

namespace LeanPool.ToomreDiskInterface

public section

theorem peak_alone_obstruction {s : Rat}
    (hs : s ≠ 0) :
    peakK (2 * (s * s)) (s * s) = 1
      ∧ peakK (8 * (s * s)) (4 * (s * s)) = 1
      ∧ s * s ≠ 4 * (s * s) := by
  have hss : s * s ≠ 0 := by
    have hp := sq_pos_of_ne hs
    grind
  refine ⟨?_, ?_, by grind⟩ <;> unfold peakK <;> grind

theorem min_alone_obstruction {K s : Rat}
    (hs : s ≠ 0) :
    minOmegaSq K (2 * (s * s)) (s * s) = K - s * s
      ∧ minOmegaSq K (4 * (s * s)) (4 * (s * s))
          = K - s * s
      ∧ s * s ≠ 4 * (s * s) := by
  have hss : s * s ≠ 0 := by
    have hp := sq_pos_of_ne hs
    grind
  refine ⟨?_, ?_, by grind⟩ <;> unfold minOmegaSq <;> grind

theorem qSq_alone_obstruction {K s : Rat}
    (hs : s ≠ 0) :
    qSq K (2 * (s * s)) (s * s) = K / (s * s)
      ∧ qSq K (4 * (s * s)) (4 * (s * s))
          = K / (s * s)
      ∧ s * s ≠ 4 * (s * s) := by
  have hss : s * s ≠ 0 := by
    have hp := sq_pos_of_ne hs
    grind
  refine ⟨?_, ?_, by grind⟩ <;> unfold qSq <;> grind

theorem width_sign_invisible (v sigma : Rat) :
    dispSq v (-sigma) = dispSq v sigma := by
  unfold dispSq; grind

theorem zero_wavenumber_blind {K B D1 D2 : Rat} :
    omegaSq K B D1 0 = omegaSq K B D2 0 := by
  unfold omegaSq; grind

theorem kill_stable_but_unstable {K B D k : Rat}
    (hK : 0 < K) (hB : 0 < B) (hD : 0 < D)
    (hq : 1 ≤ qSq K B D) :
    ¬ omegaSq K B D k < 0 := by
  intro hneg
  have hstable := (stable_all_iff hK hB hD).mpr hq
  have hk : 0 ≤ k ∨ k < 0 := by grind
  rcases hk with hk | hk
  · have h := hstable k hk
    grind
  · have hmin : minOmegaSq K B D
        ≤ omegaSq K B D k :=
      minOmegaSq_le_omegaSq hD
    have hmin_nonneg : 0 ≤ minOmegaSq K B D :=
      (minOmegaSq_nonneg_iff hK hB hD).mpr hq
    grind

theorem kill_min_claim {K B D k m : Rat}
    (hD : 0 < D) (hm : m < minOmegaSq K B D) :
    omegaSq K B D k ≠ m := by
  intro heq
  have hmin : minOmegaSq K B D
      ≤ omegaSq K B D k :=
    minOmegaSq_le_omegaSq hD
  grind

theorem kill_peak_min_mismatch {K B D : Rat}
    (hB : 0 < B) (hD : 0 < D) :
    recoveredDispSqPeak B (peakK B D)
      = recoveredDispSqMin K B (minOmegaSq K B D) := by
  rw [recoveredDispSqPeak_peak (by grind) (by grind),
    recoveredDispSqMin_min (by grind) (by grind)]

theorem kill_width_above_critical
    {K B v sigma k : Rat}
    (hK : 0 < K) (hB : 0 < B) (hv : 0 < v)
    (hw : critWidthSq K B v ≤ sigma * sigma) :
    ¬ omegaSq K B (dispSq v sigma) k < 0 := by
  have hD : 0 < dispSq v sigma :=
    dispSq_pos_of_v_ne (by grind)
  have hq : 1 ≤ qSq K B (dispSq v sigma) := by
    apply (qSq_ge_one_iff hK hB hD).mpr
    unfold dispSq critWidthSq at *
    grind
  exact kill_stable_but_unstable hK hB hD hq

theorem kill_unstable_outside_bounds
    {K B D k : Rat}
    (hK : 0 < K) (hB : 0 < B) (hD : 0 < D)
    (hneg : omegaSq K B D k < 0) :
    K / B < k ∧ k < B / D := by
  exact unstable_k_bounds hK hB hD hneg

theorem kill_band_sign_mismatch {K B D k : Rat}
    (hD : 0 < D) :
    (omegaSq K B D k < 0
      ↔ (k - peakK B D) * (k - peakK B D)
          < bandHalfSq K B D)
    ∧ (0 < omegaSq K B D k
      ↔ bandHalfSq K B D
          < (k - peakK B D) * (k - peakK B D)) := by
  exact ⟨omegaSq_neg_iff_band hD,
    omegaSq_pos_iff_band hD⟩

theorem kill_energy_ratio {h drv E0 : Rat}
    (n : Nat) :
    energyAt h drv E0 (n + 1)
      = ampFactor h drv * energyAt h drv E0 n := by
  exact energyAt_succ h drv E0 n

theorem kill_common_width_disjoint
    {B1 B2 v1 v2 sigma lo1 hi1 lo2 hi2 : Rat}
    (hB1 : 0 < B1) (hB2 : 0 < B2)
    (hv1 : 0 < v1) (hv2 : 0 < v2)
    (hlo1 : 0 < lo1) (hlo2 : 0 < lo2)
    (h1lo : lo1 ≤ peakK B1 (dispSq v1 sigma))
    (h1hi : peakK B1 (dispSq v1 sigma) ≤ hi1)
    (h2lo : lo2 ≤ peakK B2 (dispSq v2 sigma))
    (h2hi : peakK B2 (dispSq v2 sigma) ≤ hi2) :
    ¬ (recoveredWidthSqPeak B1 v1 lo1
          < recoveredWidthSqPeak B2 v2 hi2
        ∨ recoveredWidthSqPeak B2 v2 lo2
          < recoveredWidthSqPeak B1 v1 hi1) := by
  intro hdisj
  exact disjoint_width_intervals_falsify
    hB1 hB2 hv1 hv2 hlo1 hlo2
    h1lo h1hi h2lo h2hi hdisj

/-! ## Falsification mains -/

/-- Main: degeneracy_obstruction. -/
theorem degeneracy_obstruction
    {K B v s D1 D2 : Rat}
    (hs : s ≠ 0)
    :
    peakK (2 * (s * s)) (s * s)
        = peakK (8 * (s * s)) (4 * (s * s))
      ∧ minOmegaSq K (2 * (s * s)) (s * s)
          = minOmegaSq K (4 * (s * s)) (4 * (s * s))
      ∧ qSq K (2 * (s * s)) (s * s)
          = qSq K (4 * (s * s)) (4 * (s * s))
      ∧ s * s ≠ 4 * (s * s)
      ∧ dispSq v (-s) = dispSq v s
      ∧ omegaSq K B D1 0 = omegaSq K B D2 0 := by
  have hpeak := peak_alone_obstruction hs
  have hmin := min_alone_obstruction hs (K := K)
  have hq := qSq_alone_obstruction hs (K := K)
  exact ⟨by grind, by grind, by grind, hpeak.2.2,
    width_sign_invisible v s, zero_wavenumber_blind⟩

/-- Main: falsification_kill_criteria. -/
theorem falsification_kill_criteria
    {K B v sigma k m h drv E0 : Rat}
    (hK : 0 < K)
    (hB : 0 < B)
    (hv : 0 < v)
    (hq : 1 ≤ qSq K B (dispSq v sigma))
    (hm : m < minOmegaSq K B (dispSq v sigma))
    (n : Nat)
    :
    ¬ omegaSq K B (dispSq v sigma) k < 0
      ∧ omegaSq K B (dispSq v sigma) k ≠ m
      ∧ recoveredDispSqPeak B
            (peakK B (dispSq v sigma))
          = recoveredDispSqMin K B
            (minOmegaSq K B (dispSq v sigma))
      ∧ (omegaSq K B (dispSq v sigma) k < 0
          ↔ (k - peakK B (dispSq v sigma))
              * (k - peakK B (dispSq v sigma))
              < bandHalfSq K B (dispSq v sigma))
      ∧ energyAt h drv E0 (n + 1)
          = ampFactor h drv * energyAt h drv E0 n := by
  have hD : 0 < dispSq v sigma :=
    dispSq_pos_of_v_ne (by grind)
  exact ⟨kill_stable_but_unstable hK hB hD hq,
    kill_min_claim hD hm,
    kill_peak_min_mismatch hB hD,
    (kill_band_sign_mismatch hD).1,
    kill_energy_ratio n⟩

/-- Main: capstone_toomre_disk_interface. -/
theorem capstone_toomre_disk_interface
    {K B v sigma k : Rat}
    (hK : 0 < K)
    (hB : 0 < B)
    (hv : 0 < v)
    (_hs : 0 ≤ sigma)
    :
    omegaSq K B (dispSq v sigma) k
        = minOmegaSq K B (dispSq v sigma)
          + dispSq v sigma
            * (k - peakK B (dispSq v sigma))
            * (k - peakK B (dispSq v sigma))
      ∧ (1 ≤ qSq K B (dispSq v sigma)
          ↔ critDispSq K B ≤ dispSq v sigma)
      ∧ (critWidthSq K B v ≤ sigma * sigma
          ↔ ∀ j : Rat, 0 ≤ j →
              0 ≤ omegaSq K B (dispSq v sigma) j)
      ∧ (sigma * sigma < critWidthSq K B v
          ↔ ∃ j : Rat, 0 ≤ j ∧
              omegaSq K B (dispSq v sigma) j < 0)
      ∧ recoveredDispSqPeak B
            (peakK B (dispSq v sigma))
          = dispSq v sigma
      ∧ recoveredDispSqMin K B
            (minOmegaSq K B (dispSq v sigma))
          = dispSq v sigma
      ∧ recoveredWidthSq (dispSq v sigma) v
          = sigma * sigma := by
  have hD : 0 < dispSq v sigma :=
    dispSq_pos_of_v_ne (by grind)
  have hstable_iff :
      critWidthSq K B v ≤ sigma * sigma
        ↔ ∀ j : Rat, 0 ≤ j →
            0 ≤ omegaSq K B (dispSq v sigma) j := by
    constructor
    · intro hw
      have hq := (width_elimination_iff hK hB hD).mpr hw
      exact (stable_all_iff hK hB hD).mpr hq
    · intro hstable
      have hq := (stable_all_iff hK hB hD).mp hstable
      exact (width_elimination_iff hK hB hD).mp hq
  have hunstable_iff :
      sigma * sigma < critWidthSq K B v
        ↔ ∃ j : Rat, 0 ≤ j ∧
            omegaSq K B (dispSq v sigma) j < 0 := by
    constructor
    · intro hw
      have hq := (width_unstable_iff hK hB hD).mpr hw
      exact (unstable_exists_iff hK hB hD).mpr hq
    · intro hex
      have hq := (unstable_exists_iff hK hB hD).mp hex
      exact (width_unstable_iff hK hB hD).mp hq
  exact ⟨omegaSq_complete_square (by grind),
    qSq_ge_one_iff hK hB hD,
    hstable_iff, hunstable_iff,
    recoveredDispSqPeak_peak (by grind) (by grind),
    recoveredDispSqMin_min (by grind) (by grind),
    recoveredWidthSq_dispSq v sigma⟩
