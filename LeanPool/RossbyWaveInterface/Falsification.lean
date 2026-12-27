/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.RossbyWaveInterface.Attainment
public import LeanPool.RossbyWaveInterface.Regimes

/-! # Rossby wave interface: falsification

Obstructions proved: no function of a single
phase-speed readout across systems returns the
width, and no function of a single frequency
readout across systems returns the width, by
exact scaling families; the width sign is
invisible in every readout. Kill criteria exact:
nonnegative phase speed, group velocity at or
below phase speed, group velocity at or above
minus phase speed, frequency sign matching the
zonal wavenumber, group sign against the
threshold, and third-wavenumber recovered-width
mismatch each kill the candidate with no refit.
Candidate model only; claims only what Lean
proves; no added numbers, declared inputs only.
-/

namespace LeanPool.RossbyWaveInterface

public section

theorem no_phase_readout_returns_width
    (f : Rat → Rat) :
    ¬ ∀ B k l mu sigma : Rat, 0 < B → 0 ≤ mu
        → 0 < sigma
        → f (phaseSpeed B k l mu sigma) = sigma := by
  intro h
  have h1 := h 1 1 0 0 1 (by grind) (by grind)
    (by grind)
  have h2 := h 4 2 0 0 2 (by grind) (by grind)
    (by grind)
  have e1 : phaseSpeed 1 1 0 0 1 = -1 / 2 := by
    unfold phaseSpeed denom
    grind
  have e2 : phaseSpeed 4 2 0 0 2 = -1 / 2 := by
    unfold phaseSpeed denom
    grind
  rw [e1] at h1
  rw [e2] at h2
  grind

theorem no_omega_readout_returns_width
    (f : Rat → Rat) :
    ¬ ∀ B k l mu sigma : Rat, 0 < B → 0 ≤ mu
        → 0 < sigma
        → f (omega B k l mu sigma) = sigma := by
  intro h
  have h1 := h 1 1 0 0 1 (by grind) (by grind)
    (by grind)
  have h2 := h 2 2 0 0 2 (by grind) (by grind)
    (by grind)
  have e1 : omega 1 1 0 0 1 = -1 / 2 := by
    unfold omega denom
    grind
  have e2 : omega 2 2 0 0 2 = -1 / 2 := by
    unfold omega denom
    grind
  rw [e1] at h1
  rw [e2] at h2
  grind

theorem no_group_readout_returns_beta
    (f : Rat → Rat) :
    ¬ ∀ B k l mu sigma : Rat, 0 < B → 0 ≤ mu
        → 0 < sigma
        → f (groupVel B k l mu sigma) = B := by
  intro h
  have h1 := h 1 2 0 0 1 (by grind) (by grind)
    (by grind)
  have h2 := h 4 4 0 0 2 (by grind) (by grind)
    (by grind)
  have e1 : groupVel 1 2 0 0 1 = 3 / 25 := by
    unfold groupVel denom
    grind
  have e2 : groupVel 4 4 0 0 2 = 3 / 25 := by
    unfold groupVel denom
    grind
  rw [e1] at h1
  rw [e2] at h2
  grind

theorem width_sign_invisible {B k l mu sigma : Rat} :
    phaseSpeed B k l mu (-sigma)
        = phaseSpeed B k l mu sigma
      ∧ omega B k l mu (-sigma)
        = omega B k l mu sigma
      ∧ groupVel B k l mu (-sigma)
        = groupVel B k l mu sigma :=
  ⟨phaseSpeed_even_sigma, omega_even_sigma,
    groupVel_even_sigma⟩

theorem phase_nonneg_impossible {B k l mu sigma : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    ¬ 0 ≤ phaseSpeed B k l mu sigma := by
  have h : phaseSpeed B k l mu sigma < 0 :=
    phaseSpeed_neg hB hmu hs
  grind

theorem group_le_phase_impossible
    {B k l mu sigma : Rat}
    (hB : 0 < B) (hk : k ≠ 0) (hmu : 0 ≤ mu)
    (hs : sigma ≠ 0) :
    ¬ groupVel B k l mu sigma
        ≤ phaseSpeed B k l mu sigma := by
  have h : phaseSpeed B k l mu sigma
      < groupVel B k l mu sigma :=
    phase_lt_group hB hk hmu hs
  grind

theorem group_ge_neg_phase_impossible
    {B k l mu sigma : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    ¬ -phaseSpeed B k l mu sigma
        ≤ groupVel B k l mu sigma := by
  have h : groupVel B k l mu sigma
      < -phaseSpeed B k l mu sigma :=
    group_lt_neg_phase hB hmu hs
  grind

theorem omega_sign_kill {B k l mu sigma : Rat}
    (hB : 0 < B) (hk : 0 < k) (hmu : 0 ≤ mu)
    (hs : sigma ≠ 0) :
    ¬ 0 ≤ omega B k l mu sigma := by
  have h : omega B k l mu sigma < 0 :=
    omega_neg_of_k_pos hB hk hmu hs
  grind

theorem group_sign_kill {B k l mu sigma : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    (thresholdSq k l mu ≤ sigma * sigma
        → ¬ 0 < groupVel B k l mu sigma)
      ∧ (sigma * sigma ≤ thresholdSq k l mu
          → ¬ groupVel B k l mu sigma < 0) := by
  constructor
  · intro h hpos
    have h2 := (groupVel_pos_iff hB hmu hs).mp hpos
    grind
  · intro h hneg
    have h2 := (groupVel_neg_iff hB hmu hs).mp hneg
    grind

theorem third_wavenumber_kill
    {B k3 l mu sigma c3 : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : sigma ≠ 0)
    (hmismatch : recSigmaSq B c3 k3 l mu
      ≠ sigma * sigma) :
    c3 ≠ phaseSpeed B k3 l mu sigma := by
  intro h
  apply hmismatch
  rw [h]
  exact recSigmaSq_phase hB hmu hs

theorem interval_disjoint_kill
    {B k1 k2 l mu sigma clo1 chi1 clo2 chi2 : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : 0 < sigma)
    (hchi1 : chi1 < 0) (hchi2 : chi2 < 0)
    (hlo1 : clo1 ≤ phaseSpeed B k1 l mu sigma)
    (hhi1 : phaseSpeed B k1 l mu sigma ≤ chi1)
    (hlo2 : clo2 ≤ phaseSpeed B k2 l mu sigma)
    (hhi2 : phaseSpeed B k2 l mu sigma ≤ chi2) :
    ¬ recSigmaSq B chi1 k1 l mu
        < recSigmaSq B clo2 k2 l mu
      ∧ ¬ recSigmaSq B chi2 k2 l mu
        < recSigmaSq B clo1 k1 l mu :=
  disjoint_recovered_impossible hB hmu hs hchi1
    hchi2 hlo1 hhi1 hlo2 hhi2

/-! ## Main declarations: Falsification -/

theorem degeneracy_obstruction :
    (∀ f : Rat → Rat,
        ¬ ∀ B k l mu sigma : Rat, 0 < B → 0 ≤ mu
            → 0 < sigma
            → f (phaseSpeed B k l mu sigma) = sigma)
      ∧ (∀ f : Rat → Rat,
          ¬ ∀ B k l mu sigma : Rat, 0 < B → 0 ≤ mu
              → 0 < sigma
              → f (omega B k l mu sigma) = sigma)
      ∧ (∀ f : Rat → Rat,
          ¬ ∀ B k l mu sigma : Rat, 0 < B → 0 ≤ mu
              → 0 < sigma
              → f (groupVel B k l mu sigma) = B)
      ∧ (∀ B k l mu sigma : Rat,
          phaseSpeed B k l mu (-sigma)
              = phaseSpeed B k l mu sigma
            ∧ groupVel B k l mu (-sigma)
              = groupVel B k l mu sigma) := by
  exact ⟨fun f => no_phase_readout_returns_width f,
    fun f => no_omega_readout_returns_width f,
    fun f => no_group_readout_returns_beta f,
    fun B k l mu sigma =>
      ⟨phaseSpeed_even_sigma, groupVel_even_sigma⟩⟩

theorem falsification_kill_criteria
    {B k l mu sigma : Rat}
    (hB : 0 < B) (hk : 0 < k) (hmu : 0 ≤ mu)
    (hs : 0 < sigma) :
    ¬ 0 ≤ phaseSpeed B k l mu sigma
      ∧ ¬ groupVel B k l mu sigma
          ≤ phaseSpeed B k l mu sigma
      ∧ ¬ -phaseSpeed B k l mu sigma
          ≤ groupVel B k l mu sigma
      ∧ ¬ 0 ≤ omega B k l mu sigma
      ∧ (thresholdSq k l mu ≤ sigma * sigma
          → ¬ 0 < groupVel B k l mu sigma)
      ∧ (sigma * sigma ≤ thresholdSq k l mu
          → ¬ groupVel B k l mu sigma < 0)
      ∧ (∀ k3 c3 : Rat,
          recSigmaSq B c3 k3 l mu ≠ sigma * sigma
          → c3 ≠ phaseSpeed B k3 l mu sigma) := by
  have hsne : sigma ≠ 0 := by grind
  have hkill := group_sign_kill (k := k) (l := l)
    hB hmu hsne
  exact ⟨phase_nonneg_impossible hB hmu hsne,
    group_le_phase_impossible hB (by grind) hmu hsne,
    group_ge_neg_phase_impossible hB hmu hsne,
    omega_sign_kill hB hk hmu hsne,
    hkill.1, hkill.2,
    fun k3 c3 hmismatch =>
      third_wavenumber_kill hB hmu hsne hmismatch⟩

theorem capstone_rossby_wave_interface
    {B k l mu sigma d : Rat}
    (hB : 0 < B) (hk : 0 < k) (hmu : 0 ≤ mu)
    (hs : 0 < sigma) (hd : 0 < d) :
    phaseSpeed B k l mu sigma < 0
      ∧ omega B k l mu sigma
        = k * phaseSpeed B k l mu sigma
      ∧ recSigmaSq B (phaseSpeed B k l mu sigma)
          k l mu = sigma * sigma
      ∧ (0 < groupVel B k l mu sigma
          ↔ sigma * sigma < thresholdSq k l mu)
      ∧ (groupVel B k l mu sigma < 0
          ↔ thresholdSq k l mu < sigma * sigma)
      ∧ phaseSpeed B k l mu sigma
          < groupVel B k l mu sigma
      ∧ groupVel B k l mu sigma
          < -phaseSpeed B k l mu sigma
      ∧ (∃ n : Nat,
          groupVel B k l mu (widthRamp sigma d n) < 0
          ∧ ∀ m : Nat, n ≤ m
              → groupVel B k l mu (widthRamp sigma d m)
                < 0)
      ∧ (∀ f : Rat → Rat,
          ¬ ∀ B2 k2 l2 mu2 s2 : Rat, 0 < B2 → 0 ≤ mu2
              → 0 < s2
              → f (phaseSpeed B2 k2 l2 mu2 s2) = s2) := by
  have hsne : sigma ≠ 0 := by grind
  obtain ⟨n, hn, hstay, _hphase⟩ :=
    width_ramp_group_eventually_neg (k := k) (l := l)
      hB hmu hs hd
  exact ⟨phaseSpeed_neg hB hmu hsne,
    omega_eq_k_mul_phase hmu hsne,
    recSigmaSq_phase hB hmu hsne,
    groupVel_pos_iff hB hmu hsne,
    groupVel_neg_iff hB hmu hsne,
    phase_lt_group hB (by grind) hmu hsne,
    group_lt_neg_phase hB hmu hsne,
    ⟨n, hn, hstay⟩,
    fun f => no_phase_readout_returns_width f⟩
