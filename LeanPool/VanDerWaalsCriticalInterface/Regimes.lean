/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.VanDerWaalsCriticalInterface.Basic

/-! # Van der Waals critical interface: regimes and scaling

Zero width is sharp, width equal to the excluded
volume doubles it with exact critical ratios, double
width triples it, and joint scaling of attraction,
excluded volume, width, temperature, and volume
leaves pressure and critical pressure invariant
while critical volume and temperature scale.
Candidate model only. No added numbers: the scaling
factor is a declared input.
-/

namespace LeanPool.VanDerWaalsCriticalInterface

public section

theorem width_regimes {a b R T : Rat} (ha : 0 < a) (hb : 0 < b)
    (hR : 0 < R) (hT : 0 < T) :
    critV b 0 = sharpV b
      ∧ critP a b 0 = sharpP a b
      ∧ critT a b R 0 = sharpT a b R
      ∧ critV b b = 6 * b
      ∧ critP a b b = sharpP a b / 4
      ∧ critT a b R b = sharpT a b R / 2
      ∧ critV b (2 * b) = 9 * b
      ∧ critP a b (2 * b) = sharpP a b / 9
      ∧ critT a b R (2 * b) = sharpT a b R / 3
      ∧ margin a b R T (critSigma a b R T) = 0
      ∧ T = critT a b R (critSigma a b R T) := by
  have hbne : b ≠ 0 := ne_zero_of_pos hb
  refine ⟨critV_zero, critP_zero, critT_zero, ?_, ?_, ?_, ?_,
    ?_, ?_, margin_at_critSigma ha hR hT, ?_⟩
  · unfold critV; grind
  · rw [sharpP_eq]; unfold critP; grind
  · rw [sharpT_eq]; unfold critT; grind
  · unfold critV; grind
  · rw [sharpP_eq]; unfold critP; grind
  · rw [sharpT_eq]; unfold critT; grind
  · unfold critSigma
    exact (critT_recSigmaT ha hR hT).symm

theorem scaling_regimes {a b R T V sigma k v t : Rat}
    (hk : 0 < k) :
    critV (k * b) (k * sigma) = k * critV b sigma
      ∧ critT (k ^ 2 * a) (k * b) R (k * sigma)
          = k * critT a b R sigma
      ∧ critP (k ^ 2 * a) (k * b) (k * sigma)
          = critP a b sigma
      ∧ pressure (k ^ 2 * a) (k * b) R (k * T) (k * V)
            (k * sigma)
          = pressure a b R T V sigma
      ∧ recSigmaV (k * b) (k * v) = k * recSigmaV b v
      ∧ recSigmaT (k ^ 2 * a) (k * b) R (k * t)
          = k * recSigmaT a b R t := by
  have hkne : k ≠ 0 := ne_zero_of_pos hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [critV, critT, critP, pressure, recSigmaV, recSigmaT] <;>
    grind
