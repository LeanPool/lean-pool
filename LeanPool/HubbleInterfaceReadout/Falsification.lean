/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.HubbleInterfaceReadout.Regimes

import LeanPool.ScaleBridge.ThreeFront

/-! # Discrimination, sigma, obstructions, kill criteria

Candidate model only. Claims only what Lean proves.
No added numbers: coupling, sigma, distances, and
readouts are declared inputs.

An independent channel coupled to the offset by a
declared factor `k` reads a different apparent rate
unless the coupling is one or the offset is zero, so
channel comparison discriminates the candidate from
a pure rate shift. Writing the offset as coupling
times a declared width `sigma`, two distances
identify sigma exactly when the coupling is known
and nonzero; a single distance cannot fix the
rate-offset decomposition, and the coupling-width
product is all any readout sees. Kill criteria are
exact: sign constant across distances, discrepancy
ratio the inverse distance ratio, third-distance
consistency, and stable subcritical decay with no
sign flip and no finite arrival off zero.
-/

namespace LeanPool.HubbleInterfaceReadout

public section

/-- Apparent rate in an independent channel coupled
to the offset by declared factor `k`. -/
@[expose] def apparentChannel
    (H d u k : Rat) : Rat := H + k * u / d

theorem apparentChannel_eq_apparent {H d u : Rat}
    (hd : d ≠ 0) :
    apparentChannel H d u 1 = apparent H d u := by
  unfold apparentChannel
  rw [apparent_eq hd]
  grind

theorem apparentChannel_zero_coupling (H d u : Rat) :
    apparentChannel H d u 0 = H := by
  unfold apparentChannel
  grind

theorem channel_diff {H d u k : Rat} (hd : d ≠ 0) :
    apparent H d u - apparentChannel H d u k
      = (1 - k) * u / d := by
  unfold apparentChannel
  rw [apparent_eq hd]
  grind

theorem channel_diff_eq_zero_iff {H d u k : Rat}
    (hd : d ≠ 0) :
    apparent H d u - apparentChannel H d u k = 0
      ↔ k = 1 ∨ u = 0 := by
  rw [channel_diff hd]
  constructor
  · intro h
    have hnum : (1 - k) * u = 0 := by
      by_cases hc : (1 - k) * u = 0
      · exact hc
      · have : (1 - k) * u / d ≠ 0 := by grind
        exact absurd h this
    cases Rat.mul_eq_zero.mp hnum with
    | inl h1 => exact Or.inl (by grind)
    | inr h1 => exact Or.inr h1
  · rintro (h | h) <;> rw [h] <;> grind

/-- Main: channel discrimination. The channel
difference is exactly `(1-k) * u / d`, vanishes iff
coupling is one or offset is zero, unit coupling
reproduces the apparent rate, zero coupling reads
the declared rate, and below unit coupling with
positive offset and distance the channel reads
strictly below the apparent rate. -/
theorem channel_discrimination
    {H d u k : Rat} (hd : 0 < d) :
    apparent H d u - apparentChannel H d u k
        = (1 - k) * u / d
      ∧ (apparent H d u - apparentChannel H d u k = 0
        ↔ k = 1 ∨ u = 0)
      ∧ apparentChannel H d u 1 = apparent H d u
      ∧ apparentChannel H d u 0 = H
      ∧ (k < 1 → 0 < u →
        apparentChannel H d u k < apparent H d u) := by
  refine ⟨channel_diff (by grind),
    channel_diff_eq_zero_iff (by grind),
    apparentChannel_eq_apparent (by grind),
    apparentChannel_zero_coupling H d u, ?_⟩
  intro hk hu
  have hpos : 0 < (1 - k) * u / d :=
    div_pos_of_pos_of_pos
      (Rat.mul_pos (by grind) hu) hd
  have hdiff := channel_diff (H := H) (d := d) (u := u)
    (k := k) (by grind)
  grind

theorem offset_sigma_apparent {H d c sigma : Rat}
    (hd : d ≠ 0) :
    apparent H d (c * sigma) = H + c * sigma / d := by
  rw [apparent_eq hd]

theorem sigma_recovered {H d1 d2 c sigma : Rat}
    (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) (h12 : d1 ≠ d2)
    (hc : c ≠ 0) :
    recoveredOffset d1 d2 (apparent H d1 (c * sigma))
        (apparent H d2 (c * sigma)) / c = sigma := by
  have h := (recovered_of_apparent (H := H)
    (u := c * sigma) h1 h2 h12).1
  rw [h]
  grind

/-- Main: writing the offset as declared coupling
times declared width sigma, readouts at two distinct
distances recover sigma exactly when the coupling is
known and nonzero; sigma is zero iff the apparent
rate is the same at both distances; and rescaling
coupling and sigma inversely leaves every readout
unchanged, so only the product is seen. -/
theorem sigma_identification
    {H d1 d2 c sigma : Rat}
    (h1 : 0 < d1) (h2 : 0 < d2) (h12 : d1 ≠ d2)
    (hc : c ≠ 0) :
    recoveredOffset d1 d2 (apparent H d1 (c * sigma))
        (apparent H d2 (c * sigma)) / c = sigma
      ∧ (sigma = 0 ↔ apparent H d1 (c * sigma)
        = apparent H d2 (c * sigma))
      ∧ ∀ t : Rat, t ≠ 0 →
        apparent H d1 ((c * t) * (sigma / t))
          = apparent H d1 (c * sigma) := by
  refine ⟨sigma_recovered (by grind) (by grind) h12 hc,
    ?_, ?_⟩
  · constructor
    · intro h
      rw [h]
      grind [apparent_eq (by grind : d1 ≠ 0),
        apparent_eq (by grind : d2 ≠ 0)]
    · intro h
      rw [apparent_eq (by grind : d1 ≠ 0),
        apparent_eq (by grind : d2 ≠ 0)] at h
      have hne := inv_diff_ne (by grind : d1 ≠ 0)
        (by grind : d2 ≠ 0) h12
      have e : c * sigma / d1 - c * sigma / d2
          = c * sigma * (1 / d1 - 1 / d2) := by grind
      have hzero : c * sigma * (1 / d1 - 1 / d2) = 0 := by
        grind
      cases Rat.mul_eq_zero.mp hzero with
      | inl h1' =>
        cases Rat.mul_eq_zero.mp h1' with
        | inl h2' => exact absurd h2' hc
        | inr h2' => exact h2'
      | inr h1' => exact absurd h1' hne
  · intro t ht
    have e : c * t * (sigma / t) = c * sigma := by grind
    rw [e]

/-- Main: obstruction. A single distance cannot fix
the decomposition: different declared rates with
different offsets give the same apparent rate at
that distance, and the same apparent rate at a
second distance then forces the offsets to differ
in exact proportion. Unit channel coupling is
identical to the apparent readout. -/
theorem single_distance_obstruction
    {d : Rat} (hd : 0 < d) :
    ∃ H1 u1 H2 u2 : Rat, H1 ≠ H2 ∧ u1 ≠ u2
      ∧ apparent H1 d u1 = apparent H2 d u2
      ∧ ∀ d2 : Rat, d2 ≠ 0 → d2 ≠ d →
        apparent H1 d2 u1 ≠ apparent H2 d2 u2 := by
  have hd0 : d ≠ 0 := by grind
  obtain ⟨firstRate, hFirst⟩ := ScaleBridge.one_front_underdetermined (1 / d) 1 d
  obtain ⟨secondRate, hSecond⟩ := ScaleBridge.one_front_underdetermined (1 / d) 1 0
  have hRates : firstRate ≠ secondRate := by
    unfold ScaleBridge.loadModel at hFirst hSecond
    grind
  have hReadout (H u distance : Rat) (hDistance : distance ≠ 0) :
      apparent H distance u = ScaleBridge.loadModel u H (1 / distance) := by
    unfold ScaleBridge.loadModel
    rw [apparent_eq hDistance]
    grind
  refine ⟨firstRate, d, secondRate, 0, hRates, hd0, ?_, ?_⟩
  · rw [hReadout _ _ _ hd0, hReadout _ _ _ hd0, hFirst, hSecond]
  · intro d2 hd2 hd2d heq
    have hW : (1 : Rat) / d ≠ 1 / d2 := by
      exact fun h => inv_diff_ne hd0 hd2 (Ne.symm hd2d) (by grind)
    rw [hReadout _ _ _ hd2, hReadout _ _ _ hd2] at heq
    have hUnique := ScaleBridge.two_front_unique hW hFirst rfl hSecond heq.symm
    exact hd0 hUnique.1

/-- At positive distances and nonzero offset, the discrepancy has constant sign across
distance and its ratio is the inverse-distance ratio. A third readout obeys the exact
consistency condition. At gain strictly between zero and one, the nonzero discrepancy
strictly decays in magnitude, and a positive discrepancy stays positive. -/
theorem falsification_kill_criteria
    {H d1 d2 d3 g u : Rat}
    (h1 : 0 < d1) (h2 : d1 < d2) (h3 : 0 < d3)
    (hg0 : 0 < g) (hg1 : g < 1) (hu : u ≠ 0)
    (n : Nat) :
    (0 < discrepancy H d1 u
        ↔ 0 < discrepancy H d2 u)
      ∧ discrepancy H d2 u / discrepancy H d1 u
        = d1 / d2
      ∧ (apparent H d1 u - apparent H d2 u)
          * (1 / d1 - 1 / d3)
        = (apparent H d1 u - apparent H d3 u)
          * (1 / d1 - 1 / d2)
      ∧ absR (discrepancyAt H d1 g u (n + 1))
        < absR (discrepancyAt H d1 g u n)
      ∧ (0 < discrepancyAt H d1 g u n
        → 0 < discrepancyAt H d1 g u (n + 1))
      ∧ discrepancyAt H d1 g u (n + 1) ≠ 0 := by
  have hne : discrepancyAt H d1 g u n ≠ 0 := by
    by_cases hn : n = 0
    · rw [hn]
      unfold discrepancyAt
      rw [offsetAt_zero, discrepancy_eq (by grind)]
      grind
    · intro hc
      have h := (discrepancyAt_eq_zero_iff (by grind : d1 ≠ 0)
        (by omega : 0 < n)).mp hc
      cases h with
      | inl h1' => unfold factor at h1'; grind
      | inr h1' => exact hu h1'
  refine ⟨(discrepancy_sign_constant h1 (by grind)).1,
    discrepancy_ratio (by grind) (by grind) hu,
    three_distance_of_pair (by grind) (by grind) (by grind),
    abs_discrepancyAt_shrinks h1 hg0 (by grind) hne, ?_, ?_⟩
  · intro hpos
    rw [discrepancyAt_succ (by grind)]
    have hfac : 0 < factor g := by unfold factor; grind
    exact Rat.mul_pos hfac hpos
  · intro hc
    have h := (discrepancyAt_eq_zero_iff (by grind : d1 ≠ 0)
      (by omega : 0 < n + 1)).mp hc
    cases h with
    | inl h1' => unfold factor at h1'; grind
    | inr h1' => exact hu h1'

/-- Main: capstone. Discrepancy falls in exact
inverse proportion to distance, two distances
identify rate and offset exactly, stable gain
attains every tolerance, and an independent channel
below unit coupling reads strictly below the
apparent rate at positive offset. Candidate only. -/
theorem capstone_hubble_interface_readout
    {H d1 d2 g u k eps : Rat}
    (h1 : 0 < d1) (h2 : d1 < d2)
    (hg0 : 0 < g) (hg2 : g < 2)
    (hu : 0 < u) (hk : k < 1) (heps : 0 < eps) :
    absR (discrepancy H d2 u)
        < absR (discrepancy H d1 u)
      ∧ recoveredOffset d1 d2 (apparent H d1 u)
          (apparent H d2 u) = u
      ∧ recoveredRate d1 d2 (apparent H d1 u)
          (apparent H d2 u) = H
      ∧ (∃ n : Nat,
        absR (discrepancyAt H d1 g u n) < eps)
      ∧ apparentChannel H d1 u k < apparent H d1 u := by
  obtain ⟨n, hn, -⟩ := tolerance_attainment_evolution
    (H := H) h1 hg0 hg2 heps
  exact ⟨abs_discrepancy_strict_mono h1 h2 (by grind),
    (recovered_of_apparent (by grind) (by grind)
      (by grind)).1,
    (recovered_of_apparent (by grind) (by grind)
      (by grind)).2,
    ⟨n, hn⟩,
    (channel_discrimination h1).2.2.2.2 hk hu⟩

end
