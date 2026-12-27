/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.NeutrinoDensityResonance.Basic
public import LeanPool.NeutrinoDensityResonance.Evolution

/-! # Regimes: sign, side obstruction, identification,
width comparison

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared input.

Below resonance detuning is positive, above it is
negative, and the mixing readout is symmetric, so no
function of mixing and gap alone returns the potential
on both sides: a side-resolving datum is necessary,
and the signed cosine readout can recover potential when a positive
rational gap with the prescribed square is supplied. Recovering density
also requires known nonzero matter coupling. For a positive vacuum term
and positive matter potential, reversing the potential sign prevents
antineutrino resonance. Wider interface is strictly more adiabatic
with strictly smaller jump bound; sharper potential
change is strictly less. -/

namespace LeanPool.NeutrinoDensityResonance

public section

theorem regime_below {D c s A : Rat}
    (hD : 0 < D) (hs : 0 < s)
    (h : A < resonancePotential D c) :
    0 < detuning D c A
      ∧ sinSqM D c s A < 1
      ∧ (D * s) * (D * s) < gapSq D c s A := by
  refine ⟨detuning_pos_iff.mpr h,
    sinSqM_lt_one_of_ne hD hs (by grind),
    gapSq_gt_floor_of_ne (by grind)⟩

theorem regime_above {D c s A : Rat}
    (hD : 0 < D) (hs : 0 < s)
    (h : resonancePotential D c < A) :
    detuning D c A < 0
      ∧ sinSqM D c s A < 1
      ∧ (D * s) * (D * s) < gapSq D c s A := by
  refine ⟨detuning_neg_iff.mpr h,
    sinSqM_lt_one_of_ne hD hs (by grind),
    gapSq_gt_floor_of_ne (by grind)⟩

theorem regime_at {D c s : Rat}
    (hD : 0 < D) (hs : 0 < s) :
    detuning D c (resonancePotential D c) = 0
      ∧ sinSqM D c s (resonancePotential D c) = 1
      ∧ gapSq D c s (resonancePotential D c)
        = (D * s) * (D * s)
      ∧ cosSqM D c s (resonancePotential D c) = 0 := by
  refine ⟨detuning_at_resonance D c,
    sinSqM_at_resonance hD hs,
    gapSq_at_resonance D c s,
    (cosSqM_eq_zero_iff hD hs).mpr rfl⟩

theorem mirror_distinct {D c A : Rat}
    (h : A ≠ resonancePotential D c) :
    2 * resonancePotential D c - A ≠ A := by
  intro hc
  apply h
  unfold resonancePotential at *
  grind

theorem mirror_side {D c A : Rat}
    (h : A < resonancePotential D c) :
    resonancePotential D c
      < 2 * resonancePotential D c - A := by
  grind

theorem side_obstruction {D c s A : Rat}
    (h : A ≠ resonancePotential D c) :
    ¬ ∃ f : Rat → Rat → Rat,
      f (sinSqM D c s A) (gapSq D c s A) = A
      ∧ f (sinSqM D c s (2 * resonancePotential D c - A))
          (gapSq D c s (2 * resonancePotential D c - A))
        = 2 * resonancePotential D c - A := by
  rintro ⟨f, hf1, hf2⟩
  rw [sinSqM_mirror, gapSq_mirror] at hf2
  rw [hf1] at hf2
  exact mirror_distinct h hf2.symm

theorem side_obstruction_sinSqM {D c s A : Rat}
    (h : A ≠ resonancePotential D c) :
    ¬ ∃ f : Rat → Rat,
      (∀ x : Rat, f (sinSqM D c s x) = x) := by
  rintro ⟨f, hf⟩
  have h1 := hf A
  have h2 := hf (2 * resonancePotential D c - A)
  rw [sinSqM_mirror] at h2
  rw [h1] at h2
  exact mirror_distinct h h2.symm

theorem cosM_mirror {D c A gap : Rat} :
    cosM D c (2 * resonancePotential D c - A) gap
      = -cosM D c A gap := by
  unfold cosM
  rw [detuning_mirror]; grind

theorem cosM_resolves_side {D c A gap : Rat}
    (hgap : 0 < gap) (h : A ≠ resonancePotential D c) :
    cosM D c A gap ≠ 0
      ∧ cosM D c (2 * resonancePotential D c - A) gap
        = -cosM D c A gap
      ∧ A = resonancePotential D c - cosM D c A gap * gap := by
  refine ⟨?_, cosM_mirror, potential_from_cosM (by grind)⟩
  intro hc
  exact h ((cosM_eq_zero_iff (by grind : gap ≠ 0)).mp hc)

theorem density_from_cosM {D c k A gap : Rat}
    (hgap : gap ≠ 0) :
    A / k = (resonancePotential D c
      - cosM D c A gap * gap) / k := by
  have h := potential_from_cosM (D := D) (c := c)
    (A := A) (gap := gap) hgap
  rw [← h]

/-- Recover the density from signed cosine, a supplied positive rational
gap with the correct square, and a known nonzero matter coupling. -/
theorem matter_density_from_signed_cosine {D c s k rho gap : Rat}
    (coupling : k ≠ 0) (gap_pos : 0 < gap)
    (gap_square : gap * gap = gapSq D c s (matterPotential k rho)) :
    rho = (resonancePotential D c - cosM D c (matterPotential k rho) gap * gap) / k ∧
      cosM D c (matterPotential k rho) gap * cosM D c (matterPotential k rho) gap =
        cosSqM D c s (matterPotential k rho) := by
  have gap_ne : gap ≠ 0 := by grind
  refine ⟨?_, cosM_sq gap_square gap_ne⟩
  rw [← density_from_cosM (D := D) (c := c) gap_ne]
  unfold matterPotential
  grind

theorem anti_regime {D c s A : Rat}
    (hD : 0 < D) (hc : 0 < c) (hs : 0 < s) (hA : 0 < A) :
    detuning D c (antiPotential A) ≠ 0
      ∧ 0 < detuning D c (antiPotential A)
      ∧ gapSq D c s A < gapSq D c s (antiPotential A)
      ∧ sinSqM D c s (antiPotential A) < sinSqM D c s A
      ∧ sinSqM D c s (antiPotential A) < 1 := by
  refine ⟨anti_no_resonance hD hc hA,
    by rw [anti_detuning]
       have := Rat.mul_pos hD hc; grind,
    anti_gapSq_gt hD hc hA,
    anti_sinSqM_lt hD hc hs hA,
    sinSqM_lt_one_of_ne hD hs ?_⟩
  intro hc2
  apply anti_no_resonance hD hc hA
  rw [hc2]
  exact detuning_at_resonance D c

theorem anti_density_no_resonance {D c k rho : Rat}
    (hD : 0 < D) (hc : 0 < c) (hk : 0 < k) (hrho : 0 < rho) :
    detuning D c (antiPotential (matterPotential k rho))
      ≠ 0 :=
  anti_no_resonance hD hc (matterPotential_pos hk hrho)

theorem width_comparison_gamma {D s sigma1 sigma2 delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hdel : 0 < delta)
    (h : sigma1 < sigma2) :
    adiabaticGamma D s sigma1 delta
      < adiabaticGamma D s sigma2 delta :=
  gamma_mono_sigma hD hs hdel h

theorem width_comparison_jump {D s sigma1 sigma2 delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (h1 : 0 < sigma1)
    (hdel : 0 < delta) (h : sigma1 < sigma2) :
    jumpBound (adiabaticGamma D s sigma2 delta)
      < jumpBound (adiabaticGamma D s sigma1 delta) := by
  apply jumpBound_antitone
  · have hg := gamma_pos hD hs h1 hdel; grind
  · exact gamma_mono_sigma hD hs hdel h

theorem delta_comparison_gamma {D s sigma delta1 delta2 : Rat}
    (hD : 0 < D) (hs : 0 < s) (hsig : 0 < sigma)
    (hd1 : 0 < delta1) (h : delta1 < delta2) :
    adiabaticGamma D s sigma delta2
      < adiabaticGamma D s sigma delta1 :=
  gamma_mono_delta hD hs hsig hd1 h

theorem delta_comparison_jump {D s sigma delta1 delta2 : Rat}
    (hD : 0 < D) (hs : 0 < s) (hsig : 0 < sigma)
    (hd1 : 0 < delta1) (h : delta1 < delta2) :
    jumpBound (adiabaticGamma D s sigma delta1)
      < jumpBound (adiabaticGamma D s sigma delta2) := by
  apply jumpBound_antitone
  · have hg := gamma_pos hD hs hsig (show (0 : Rat) < delta2 by grind); grind
  · exact gamma_mono_delta hD hs hsig hd1 h

theorem gamma_regimes {D s sigma delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hsig : 0 < sigma)
    (hdel : 0 < delta) :
    (sigma < sigmaStar D s delta
        → adiabaticGamma D s sigma delta < 1
          ∧ 1 / 2 < jumpBound
              (adiabaticGamma D s sigma delta))
      ∧ (sigmaStar D s delta < sigma
        → 1 < adiabaticGamma D s sigma delta
          ∧ jumpBound (adiabaticGamma D s sigma delta)
            < 1 / 2)
      ∧ (sigma = sigmaStar D s delta
        → adiabaticGamma D s sigma delta = 1
          ∧ jumpBound (adiabaticGamma D s sigma delta)
            = 1 / 2) := by
  have hg := gamma_pos hD hs hsig hdel
  refine ⟨fun h => ⟨(gamma_lt_one_iff hD hs hdel).mpr h, ?_⟩,
    fun h => ⟨?_, ?_⟩,
    fun h => ⟨(gamma_eq_one_iff hD hs hdel).mpr h, ?_⟩⟩
  · have hlt := (gamma_lt_one_iff hD hs hdel).mpr h
    have := jumpBound_antitone (g1 := adiabaticGamma
      D s sigma delta) (g2 := 1) (by grind) hlt
    rw [jumpBound_at_one] at this
    exact this
  · have h1 := gamma_mono_sigma hD hs hdel h
    rw [gamma_at_sigmaStar hD hs hdel] at h1
    exact h1
  · have hge : sigmaStar D s delta ≤ sigma := by grind
    have hle := (jumpBound_le_half_iff (by grind :
      (0 : Rat) ≤ adiabaticGamma D s sigma delta)).mpr
      ((gamma_ge_one_iff hD hs hdel).mpr hge)
    by_cases he : jumpBound (adiabaticGamma D s sigma delta)
        = 1 / 2
    · exfalso
      have hgamma : adiabaticGamma D s sigma delta = 1 := by
        by_cases hg1 : adiabaticGamma D s sigma delta = 1
        · exact hg1
        · exfalso
          have hgt : 1 < adiabaticGamma D s sigma delta := by
            have h1 := gamma_mono_sigma hD hs hdel h
            rw [gamma_at_sigmaStar hD hs hdel] at h1
            exact h1
          have := jumpBound_antitone (g1 := (1 : Rat))
            (g2 := adiabaticGamma D s sigma delta)
            (by grind) hgt
          rw [jumpBound_at_one] at this
          grind
      have := (gamma_eq_one_iff hD hs hdel).mp hgamma
      grind
    · grind
  · rw [(gamma_eq_one_iff hD hs hdel).mpr h,
      jumpBound_at_one]

theorem sinSqM_far_bound {D c s A : Rat}
    (hD : 0 < D) (hs : 0 < s)
    (h : (D * s) * (D * s)
      < detuning D c A * detuning D c A) :
    sinSqM D c s A < 1 / 2 := by
  unfold sinSqM gapSq
  have hnum : 0 < (D * s) * (D * s) :=
    Rat.mul_pos (Rat.mul_pos hD hs) (Rat.mul_pos hD hs)
  rw [Rat.div_lt_iff (by
    have h1 := sq_nonneg (detuning D c A); grind :
    (0 : Rat) < detuning D c A * detuning D c A
      + (D * s) * (D * s))]
  grind

theorem sinSqM_near_bound {D c s A : Rat}
    (hD : 0 < D) (hs : 0 < s)
    (h : detuning D c A * detuning D c A
      < (D * s) * (D * s)) :
    1 / 2 < sinSqM D c s A := by
  unfold sinSqM gapSq
  have hnum : 0 < (D * s) * (D * s) :=
    Rat.mul_pos (Rat.mul_pos hD hs) (Rat.mul_pos hD hs)
  rw [Rat.lt_div_iff (by
    have h1 := sq_nonneg (detuning D c A); grind :
    (0 : Rat) < detuning D c A * detuning D c A
      + (D * s) * (D * s))]
  grind

/-! ## Main results: regimes -/

theorem antineutrino_sign_obstruction {D c s k rho A : Rat}
    (hD : 0 < D) (hc : 0 < c) (hs : 0 < s) (hk : 0 < k)
    (hrho : 0 < rho) (hA : 0 < A) :
    detuning D c (antiPotential A) ≠ 0
      ∧ detuning D c
          (antiPotential (matterPotential k rho)) ≠ 0
      ∧ gapSq D c s A < gapSq D c s (antiPotential A)
      ∧ sinSqM D c s (antiPotential A) < sinSqM D c s A
      ∧ sinSqM D c s (antiPotential A) < 1
      ∧ sinSqM D c s (resonancePotential D c) = 1 := by
  have h := anti_regime hD hc hs hA
  refine ⟨h.1,
    anti_density_no_resonance hD hc hk hrho,
    h.2.2.1, h.2.2.2.1, h.2.2.2.2,
    sinSqM_at_resonance hD hs⟩

theorem resonance_side_obstruction {D c s A : Rat}
    (hD : 0 < D) (hs : 0 < s)
    (h : A ≠ resonancePotential D c) :
    sinSqM D c s (2 * resonancePotential D c - A)
        = sinSqM D c s A
      ∧ gapSq D c s (2 * resonancePotential D c - A)
        = gapSq D c s A
      ∧ 2 * resonancePotential D c - A ≠ A
      ∧ (¬ ∃ f : Rat → Rat → Rat,
          f (sinSqM D c s A) (gapSq D c s A) = A
          ∧ f (sinSqM D c s
                (2 * resonancePotential D c - A))
              (gapSq D c s
                (2 * resonancePotential D c - A))
            = 2 * resonancePotential D c - A)
      ∧ (¬ ∃ f : Rat → Rat,
          ∀ x : Rat, f (sinSqM D c s x) = x) := by
  have _hD := hD
  have _hs := hs
  refine ⟨sinSqM_mirror D c s A,
    gapSq_mirror D c s A,
    mirror_distinct h,
    side_obstruction h,
    side_obstruction_sinSqM h⟩

theorem density_identification_from_cos {D c s A gap : Rat}
    (hD : 0 < D) (hs : 0 < s) (hgap : 0 < gap)
    (hgapSq : gap * gap = gapSq D c s A) :
    A = resonancePotential D c - cosM D c A gap * gap
      ∧ cosM D c A gap * cosM D c A gap = cosSqM D c s A
      ∧ (cosM D c A gap = 0 ↔ A = resonancePotential D c)
      ∧ (A < resonancePotential D c → 0 < cosM D c A gap)
      ∧ (resonancePotential D c < A → cosM D c A gap < 0)
      ∧ cosM D c (2 * resonancePotential D c - A) gap
        = -cosM D c A gap := by
  have _hD := hD
  have _hs := hs
  refine ⟨potential_from_cosM (by grind),
    cosM_sq hgapSq (by grind),
    cosM_eq_zero_iff (by grind),
    fun h => cosM_sign_below hgap h,
    fun h => cosM_sign_above hgap h,
    cosM_mirror⟩

theorem width_comparison {D s sigma1 sigma2 delta1 delta2 : Rat}
    (hD : 0 < D) (hs : 0 < s) (h1 : 0 < sigma1)
    (hd1 : 0 < delta1) (hsigma : sigma1 < sigma2)
    (hdelta : delta1 < delta2) :
    adiabaticGamma D s sigma1 delta1
        < adiabaticGamma D s sigma2 delta1
      ∧ jumpBound (adiabaticGamma D s sigma2 delta1)
        < jumpBound (adiabaticGamma D s sigma1 delta1)
      ∧ adiabaticGamma D s sigma1 delta2
        < adiabaticGamma D s sigma1 delta1
      ∧ jumpBound (adiabaticGamma D s sigma1 delta1)
        < jumpBound (adiabaticGamma D s sigma1 delta2) := by
  refine ⟨gamma_mono_sigma hD hs hd1 hsigma,
    width_comparison_jump hD hs h1 hd1 hsigma,
    gamma_mono_delta hD hs h1 hd1 hdelta,
    delta_comparison_jump hD hs h1 hd1 hdelta⟩
