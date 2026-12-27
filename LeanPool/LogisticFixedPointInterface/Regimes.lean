/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.LogisticFixedPointInterface.Basic

/-! # Logistic fixed-point interface: regimes and scaling

Zero width is sharp, width equal to scale halves
the effective parameter, double scale width thirds
it, and at the two critical widths the readouts
take their boundary values. Joint scale-width
scaling leaves every readout invariant while the
critical and recovered widths scale; sharp-parameter
scaling multiplies the effective parameter exactly.
Candidate model only. No added numbers: scaling is
a declared input.
-/

namespace LeanPool.LogisticFixedPointInterface

public section

theorem effR_scale_width {R H : Rat} (hH : 0 < H) :
    effR R H H = R / 2 := by
  unfold effR
  have e : H ≠ 0 := by grind
  grind

theorem effR_double_scale_width {R H : Rat} (hH : 0 < H) :
    effR R H (2 * H) = R / 3 := by
  unfold effR
  have e : H ≠ 0 := by grind
  grind

theorem xStar_scale_width {R H : Rat} (hR : 0 < R)
    (hH : 0 < H) : xStar R H H = 1 - 2 / R := by
  rw [xStar_eq, effR_scale_width hH]
  have e : R ≠ 0 := by grind
  grind

theorem xStar_double_scale_width {R H : Rat} (hR : 0 < R)
    (hH : 0 < H) : xStar R H (2 * H) = 1 - 3 / R := by
  rw [xStar_eq, effR_double_scale_width hH]
  have e : R ≠ 0 := by grind
  grind

theorem multOf_scale_width {R H : Rat} (hH : 0 < H) :
    multOf R H H = 2 - R / 2 := by
  unfold multOf
  rw [effR_scale_width hH]

theorem multOf_double_scale_width {R H : Rat} (hH : 0 < H) :
    multOf R H (2 * H) = 2 - R / 3 := by
  unfold multOf
  rw [effR_double_scale_width hH]

theorem width_regimes {R H : Rat} (hR : 0 < R)
    (hH : 0 < H) :
    effR R H 0 = R
      ∧ xStar R H 0 = sharpFixed R
      ∧ multOf R H 0 = sharpMult R
      ∧ effR R H H = R / 2
      ∧ xStar R H H = 1 - 2 / R
      ∧ multOf R H H = 2 - R / 2
      ∧ effR R H (2 * H) = R / 3
      ∧ xStar R H (2 * H) = 1 - 3 / R
      ∧ multOf R H (2 * H) = 2 - R / 3
      ∧ (1 < R → effR R H (sigma1 R H) = 1
          ∧ xStar R H (sigma1 R H) = 0
          ∧ multOf R H (sigma1 R H) = 1)
      ∧ (3 < R → effR R H (sigma3 R H) = 3
          ∧ xStar R H (sigma3 R H) = 2 / 3
          ∧ multOf R H (sigma3 R H) = -1)
      ∧ (∀ sigma : Rat, 0 ≤ sigma →
          effR R H sigma ≤ R ∧ xStar R H sigma ≤ sharpFixed R
            ∧ sharpMult R ≤ multOf R H sigma) := by
  exact ⟨effR_zero hH, xStar_zero hH, multOf_zero hH,
    effR_scale_width hH, xStar_scale_width hR hH,
    multOf_scale_width hH, effR_double_scale_width hH,
    xStar_double_scale_width hR hH,
    multOf_double_scale_width hH,
    fun h1 => ⟨effR_sigma1 hR hH h1, xStar_sigma1 hR hH h1,
      multOf_sigma1 hR hH h1⟩,
    fun h3 => ⟨effR_sigma3 hR hH h3, xStar_sigma3 hR hH h3,
      multOf_sigma3 hR hH h3⟩,
    fun sigma hs => ⟨effR_le hR hH hs,
      xStar_le_sharp hR hH hs, multOf_ge_sharp hR hH hs⟩⟩

theorem effR_joint_scaling {R H sigma k : Rat}
    (hk : 0 < k) (hH : 0 < H) (hs : 0 ≤ sigma) :
    effR R (k * H) (k * sigma) = effR R H sigma := by
  unfold effR
  have e1 : k ≠ 0 := by grind
  have e2 : H + sigma ≠ 0 := by grind
  grind

theorem sigma3_scaling {R H k : Rat} :
    sigma3 R (k * H) = k * sigma3 R H := by
  unfold sigma3; grind

theorem sigma1_scaling {R H k : Rat} :
    sigma1 R (k * H) = k * sigma1 R H := by
  unfold sigma1; grind

theorem recSigmaX_scaling {R H x k : Rat} :
    recSigmaX R (k * H) x = k * recSigmaX R H x := by
  unfold recSigmaX; grind

theorem effR_R_scaling {R H sigma k : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    effR (k * R) H sigma = k * effR R H sigma := by
  unfold effR
  have e : H + sigma ≠ 0 := by grind
  grind

theorem scaling_regimes {R H sigma k x : Rat}
    (_hR : 0 < R) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hk : 0 < k) :
    effR R (k * H) (k * sigma) = effR R H sigma
      ∧ xStar R (k * H) (k * sigma) = xStar R H sigma
      ∧ multOf R (k * H) (k * sigma) = multOf R H sigma
      ∧ sigma3 R (k * H) = k * sigma3 R H
      ∧ sigma1 R (k * H) = k * sigma1 R H
      ∧ recSigmaX R (k * H) x = k * recSigmaX R H x
      ∧ effR (k * R) H sigma = k * effR R H sigma
      ∧ xStar (k * R) H sigma
        = 1 - 1 / (k * effR R H sigma)
      ∧ multOf (k * R) H sigma = 2 - k * effR R H sigma
      ∧ effR R (k * H) sigma
        = k * R * H / (k * H + sigma) := by
  have hjoint : effR R (k * H) (k * sigma) = effR R H sigma :=
    effR_joint_scaling hk hH hs
  refine ⟨hjoint, ?_, ?_, sigma3_scaling, sigma1_scaling,
    recSigmaX_scaling, effR_R_scaling hH hs, ?_, ?_, ?_⟩
  · unfold xStar fixedPt
    rw [hjoint]
  · unfold multOf
    rw [hjoint]
  · unfold xStar fixedPt
    rw [effR_R_scaling hH hs]
  · unfold multOf
    rw [effR_R_scaling hH hs]
  · unfold effR; grind

end

end LeanPool.LogisticFixedPointInterface
