/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.RossbyWaveInterface.Basic

/-! # Rossby wave interface: regimes and scaling

Zero width is exactly the sharp Rossby relation;
squared width equal to the sharp denominator
halves the phase speed; zero zonal wavenumber
gives zero frequency and westward group velocity;
with no transverse part the group velocity is
exactly minus the phase speed; large width traps
the phase speed by beta over width squared.
Joint wavenumber scaling is exact: denominator
scales by t squared, phase and group velocities
by one over t squared, frequency by one over t,
and recovered squared width by t squared.
Candidate model only; claims only what Lean
proves; no added numbers, declared inputs only.
-/

namespace LeanPool.RossbyWaveInterface

public section

theorem phaseSpeed_zero_k {B l mu sigma : Rat} :
    phaseSpeed B 0 l mu sigma
      = -B / transverse l mu sigma := by
  unfold phaseSpeed denom transverse
  grind

theorem groupVel_zero_k_eq {B l mu sigma : Rat}
    (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    groupVel B 0 l mu sigma
      = -B / transverse l mu sigma := by
  unfold groupVel denom transverse
  have ht : (0:Rat) < l * l + mu + sigma * sigma := by
    have h := transverse_pos_of_sigma (l := l)
      (mu := mu) hmu hs
    unfold transverse at h
    exact h
  have hne : l * l + mu + sigma * sigma ≠ 0 := by
    grind
  grind

theorem groupVel_zero_k_eq_phase {B l mu sigma : Rat}
    (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    groupVel B 0 l mu sigma
      = phaseSpeed B 0 l mu sigma := by
  rw [groupVel_zero_k_eq hmu hs, phaseSpeed_zero_k]

theorem denom_scaling {t k l mu sigma : Rat} :
    denom (t * k) (t * l) (t * t * mu) (t * sigma)
      = t * t * denom k l mu sigma := by
  unfold denom
  grind

theorem phaseSpeed_scaling {B t k l mu sigma : Rat}
    (ht : t ≠ 0) (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    phaseSpeed B (t * k) (t * l) (t * t * mu)
        (t * sigma)
      = phaseSpeed B k l mu sigma / (t * t) := by
  unfold phaseSpeed
  rw [denom_scaling]
  have hd : denom k l mu sigma ≠ 0 := by
    have h : 0 < denom k l mu sigma :=
      denom_pos_of_sigma hmu hs
    grind
  have ht2 : t * t ≠ 0 := mul_ne_zero_of_ne ht ht
  grind

theorem omega_scaling {B t k l mu sigma : Rat}
    (ht : t ≠ 0) (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    omega B (t * k) (t * l) (t * t * mu) (t * sigma)
      = omega B k l mu sigma / t := by
  unfold omega
  rw [denom_scaling]
  have hd : denom k l mu sigma ≠ 0 := by
    have h : 0 < denom k l mu sigma :=
      denom_pos_of_sigma hmu hs
    grind
  grind

theorem groupVel_scaling {B t k l mu sigma : Rat}
    (ht : t ≠ 0) (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    groupVel B (t * k) (t * l) (t * t * mu)
        (t * sigma)
      = groupVel B k l mu sigma / (t * t) := by
  unfold groupVel
  rw [denom_scaling]
  have hd : denom k l mu sigma ≠ 0 := by
    have h : 0 < denom k l mu sigma :=
      denom_pos_of_sigma hmu hs
    grind
  have ht2 : t * t ≠ 0 := mul_ne_zero_of_ne ht ht
  grind

theorem phaseSpeed_beta_scaling
    {B t k l mu sigma : Rat} :
    phaseSpeed (t * B) k l mu sigma
      = t * phaseSpeed B k l mu sigma := by
  unfold phaseSpeed
  by_cases hd : denom k l mu sigma = 0
  · rw [hd]; grind
  · grind

theorem omega_beta_scaling {B t k l mu sigma : Rat} :
    omega (t * B) k l mu sigma
      = t * omega B k l mu sigma := by
  unfold omega
  by_cases hd : denom k l mu sigma = 0
  · rw [hd]; grind
  · grind

theorem groupVel_beta_scaling
    {B t k l mu sigma : Rat} :
    groupVel (t * B) k l mu sigma
      = t * groupVel B k l mu sigma := by
  unfold groupVel
  by_cases hd : denom k l mu sigma = 0
  · rw [hd]; grind
  · grind

theorem recSigmaSq_scaling {B c t k l mu : Rat}
    (ht : t ≠ 0) (hc : c ≠ 0) :
    recSigmaSq B (c / (t * t)) (t * k)
        (t * l) (t * t * mu)
      = t * t * recSigmaSq B c k l mu := by
  have ht2 : t * t ≠ 0 := mul_ne_zero_of_ne ht ht
  have hy : c / (t * t) ≠ 0 := by
    intro h
    have h2 : c = (c / (t * t)) * (t * t) := by grind
    rw [h] at h2
    grind
  have heq : -B / (c / (t * t))
      = t * t * (-B / c) := by
    have key1 : (-B / (c / (t * t)))
          * (c / (t * t)) = -B :=
      Rat.div_mul_cancel hy
    have key2 : (t * t * (-B / c)) * (c / (t * t))
        = -B := by
      have e1 : (t * t * (-B / c)) * (c / (t * t))
          = (-B / c * c) * ((t * t) / (t * t)) := by
        grind
      rw [e1, Rat.div_mul_cancel hc]
      have hdiv1 : (t * t) / (t * t) = 1 := by grind
      rw [hdiv1]
      grind
    have h3 : -B / (c / (t * t))
        = ((-B / (c / (t * t)))
          * (c / (t * t))) / (c / (t * t)) := by grind
    rw [h3, key1, ← key2]
    grind
  unfold recSigmaSq sharpDenom
  rw [heq]
  grind

theorem thresholdSq_scaling {t k l mu : Rat} :
    thresholdSq (t * k) (t * l) (t * t * mu)
      = t * t * thresholdSq k l mu := by
  unfold thresholdSq
  grind

theorem transverse_scaling {t l mu sigma : Rat} :
    transverse (t * l) (t * t * mu) (t * sigma)
      = t * t * transverse l mu sigma := by
  unfold transverse
  grind

theorem phaseSpeed_invariant_family
    {B k l mu sigma : Rat} :
    phaseSpeed (4 * B) (2 * k) (2 * l) (4 * mu)
        (2 * sigma)
      = phaseSpeed B k l mu sigma := by
  unfold phaseSpeed denom
  by_cases hd : k * k + l * l + mu + sigma * sigma
      = 0
  · have h2 : (2 * k) * (2 * k) + (2 * l) * (2 * l)
        + 4 * mu + (2 * sigma) * (2 * sigma) = 0 := by
      grind
    rw [hd, h2]
    grind
  · grind

theorem omega_invariant_family {B k l mu sigma : Rat} :
    omega (2 * B) (2 * k) (2 * l) (4 * mu)
        (2 * sigma)
      = omega B k l mu sigma := by
  unfold omega denom
  by_cases hd : k * k + l * l + mu + sigma * sigma
      = 0
  · have h2 : (2 * k) * (2 * k) + (2 * l) * (2 * l)
        + 4 * mu + (2 * sigma) * (2 * sigma) = 0 := by
      grind
    rw [hd, h2]
    grind
  · grind

/-! ## Main declarations: Regimes -/

theorem width_regimes
    {B k l mu sigma : Rat}
    (hB : 0 < B) (hk : k ≠ 0) (hmu : 0 ≤ mu)
    (hs : 0 < sigma) :
    phaseSpeed B k l mu 0
        = -B / sharpDenom k l mu
      ∧ (0 < groupVel B k l mu 0
          ↔ l * l + mu < k * k)
      ∧ (sigma * sigma = sharpDenom k l mu
          → phaseSpeed B k l mu sigma
            = phaseSpeed B k l mu 0 / 2)
      ∧ omega B 0 l mu sigma = 0
      ∧ groupVel B 0 l mu sigma < 0
      ∧ groupVel B 0 l mu sigma
          = phaseSpeed B 0 l mu sigma
      ∧ groupVel B k 0 0 0 = -phaseSpeed B k 0 0 0
      ∧ -phaseSpeed B k l mu sigma
          ≤ B / (sigma * sigma)
      ∧ phaseSpeed B k l mu (-sigma)
          = phaseSpeed B k l mu sigma
      ∧ omega B (-k) l mu sigma
          = -omega B k l mu sigma := by
  have hsne : sigma ≠ 0 := by grind
  exact ⟨phaseSpeed_sharp,
    groupVel_sharp_pos_iff hB hk hmu,
    fun h => phaseSpeed_half_at_equal h,
    omega_zero_k,
    groupVel_at_zero_k hB hmu hsne,
    groupVel_zero_k_eq_phase hmu hsne,
    groupVel_eq_neg_phase_of_transverse_zero hk,
    neg_phaseSpeed_le hB hmu hsne,
    phaseSpeed_even_sigma,
    omega_odd_k⟩

theorem scaling_regimes
    {B t k l mu sigma : Rat}
    (ht : 0 < t) (hmu : 0 ≤ mu) (hs : 0 < sigma) :
    denom (t * k) (t * l) (t * t * mu) (t * sigma)
        = t * t * denom k l mu sigma
      ∧ phaseSpeed B (t * k) (t * l) (t * t * mu)
            (t * sigma)
          = phaseSpeed B k l mu sigma / (t * t)
      ∧ omega B (t * k) (t * l) (t * t * mu)
            (t * sigma)
          = omega B k l mu sigma / t
      ∧ groupVel B (t * k) (t * l) (t * t * mu)
            (t * sigma)
          = groupVel B k l mu sigma / (t * t)
      ∧ phaseSpeed (t * B) k l mu sigma
          = t * phaseSpeed B k l mu sigma
      ∧ thresholdSq (t * k) (t * l) (t * t * mu)
          = t * t * thresholdSq k l mu
      ∧ transverse (t * l) (t * t * mu) (t * sigma)
          = t * t * transverse l mu sigma
      ∧ (∀ c : Rat, c ≠ 0
          → recSigmaSq B (c / (t * t))
              (t * k) (t * l) (t * t * mu)
            = t * t * recSigmaSq B c k l mu) := by
  have htne : t ≠ 0 := by grind
  have hsne : sigma ≠ 0 := by grind
  exact ⟨denom_scaling,
    phaseSpeed_scaling htne hmu hsne,
    omega_scaling htne hmu hsne,
    groupVel_scaling htne hmu hsne,
    phaseSpeed_beta_scaling,
    thresholdSq_scaling,
    transverse_scaling,
    fun c hc => recSigmaSq_scaling htne hc⟩
