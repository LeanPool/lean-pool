/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.FabryPerotInterface.Basic

/-! # Fabry-Perot interface: regimes and scaling

Zero width is sharp, width equal to scale halves
the effective coefficient, double scale width
thirds it, and at the critical width the trough
sits exactly at half maximum. Joint scale-width
scaling leaves every readout invariant while the
critical and recovered widths scale; coefficient
scaling trades exactly against phase load.
Candidate model only. No added numbers: scaling is
a declared input.
-/

namespace LeanPool.FabryPerotInterface

public section

theorem effF_scale_width {F H : Rat} (hH : 0 < H) :
    effF F H H = F / 2 := by
  unfold effF
  have e : H ≠ 0 := by grind
  grind

theorem effF_double_scale_width {F H : Rat} (hH : 0 < H) :
    effF F H (2 * H) = F / 3 := by
  unfold effF
  have e : H ≠ 0 := by grind
  grind

theorem width_regimes {F H sigma : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    effF F H 0 = F
      ∧ trough F H 0 = 1 / (1 + F)
      ∧ contrast F H 0 = F / (2 + F)
      ∧ halfS F H 0 = 1 / F
      ∧ effF F H H = F / 2
      ∧ trough F H H = 2 / (2 + F)
      ∧ contrast F H H = F / (4 + F)
      ∧ halfS F H H = 2 / F
      ∧ effF F H (2 * H) = F / 3
      ∧ trough F H (2 * H) = 3 / (3 + F)
      ∧ (0 ≤ critSigma F H →
          trough F H (critSigma F H) = 1 / 2
          ∧ effF F H (critSigma F H) = 1)
      ∧ 1 / (1 + F) ≤ trough F H sigma
      ∧ 1 / F ≤ halfS F H sigma := by
  refine ⟨effF_zero hH, trough_sharp hH, ?_, ?_,
    effF_scale_width hH, ?_, ?_, ?_,
    effF_double_scale_width hH, ?_, ?_, ?_, ?_⟩
  · unfold contrast
    rw [effF_zero hH]
  · unfold halfS
    rw [effF_zero hH]
  · rw [trough_eq, effF_scale_width hH]
    have e : (2 + F) ≠ 0 := by grind
    grind
  · unfold contrast
    rw [effF_scale_width hH]
    have e1 : F ≠ 0 := by grind
    have e2 : (4 + F) ≠ 0 := by grind
    grind
  · unfold halfS
    rw [effF_scale_width hH]
    have e : F ≠ 0 := by grind
    grind
  · rw [trough_eq, effF_double_scale_width hH]
    have e : (3 + F) ≠ 0 := by grind
    grind
  · intro hcrit
    have heff : effF F H (critSigma F H) = 1 :=
      (effF_eq_one_iff hF hH hcrit).mpr rfl
    refine ⟨?_, heff⟩
    rw [trough_eq, heff]; grind
  · rw [← trough_sharp hH]
    exact trough_mono_sigma hF hH (by grind) hs
  · have h1 : halfS F H 0 ≤ halfS F H sigma := by
      by_cases hs0 : sigma = 0
      · grind
      · have hlt := halfS_strictMono_sigma hF hH (by grind)
          (show 0 < sigma by grind)
        grind
    have h2 : halfS F H 0 = 1 / F := by
      unfold halfS
      rw [effF_zero hH]
    grind

theorem scaling_regimes {F H sigma s k t : Rat}
    (_hF : 0 < F) (hH : 0 < H) (hs : 0 ≤ sigma)
    (_hv : 0 ≤ s) (hk : 0 < k) :
    effF F (k * H) (k * sigma) = effF F H sigma
      ∧ transmit F (k * H) (k * sigma) s
        = transmit F H sigma s
      ∧ trough F (k * H) (k * sigma) = trough F H sigma
      ∧ contrast F (k * H) (k * sigma) = contrast F H sigma
      ∧ critSigma F (k * H) = k * critSigma F H
      ∧ recSigma F (k * H) s t = k * recSigma F H s t
      ∧ effF (k * F) H sigma = k * effF F H sigma
      ∧ transmit (k * F) H sigma (s / k)
        = transmit F H sigma s
      ∧ halfS F (k * H) (k * sigma) = halfS F H sigma := by
  have heff : effF F (k * H) (k * sigma)
      = effF F H sigma := by
    unfold effF
    have e1 : k ≠ 0 := by grind
    have e2 : (H + sigma) ≠ 0 := by grind
    grind
  refine ⟨heff, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold transmit
    rw [heff]
  · unfold trough transmit
    rw [heff]
  · unfold contrast
    rw [heff]
  · unfold critSigma; grind
  · unfold recSigma; grind
  · unfold effF; grind
  · unfold transmit airy effF
    have e1 : k ≠ 0 := by grind
    have e2 : (H + sigma) ≠ 0 := by grind
    grind
  · unfold halfS
    rw [heff]
