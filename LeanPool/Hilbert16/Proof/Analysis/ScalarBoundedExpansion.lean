/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.ScalarExponentialComparison
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # A bounded expanding scalar coordinate vanishes -/

@[expose] public section

open Set Filter
open scoped Topology
namespace Hilbert16

/-- A bounded coordinate whose squared amplitude expands at a positive rate starts at zero.
Source: corrected §2.4, lines 265–267, the confined-orbit characterization in G09A8.
For each T≥0 apply exponential comparison to w(T-s)^2 on [0,T]. Its derivative is
-2*w*w'≤-2c*w². Thus w(0)^2≤R² exp(-2cT), which tends to zero. Squaring treats
both signs and the zero coordinate without requiring a sign-preservation theorem. -/
theorem scalarBoundedExpansion (w d : ℝ → ℝ) (R c : ℝ) (hc : 0 < c)
    (hd : ∀ t ≥ 0, HasDerivAt w (d t) t)
    (hbound : ∀ t ≥ 0, |w t| ≤ R)
    (hgrow : ∀ t ≥ 0, c * (w t) ^ 2 ≤ w t * d t) : w 0 = 0 := by
  have hdec (T : ℝ) (hT : 0 ≤ T) : (w 0)^2 ≤ R^2 * Real.exp (-(2*c) * T) := by
    have hcomp := scalarExponentialComparison (K := -(2*c)) hT
      (f := fun s ↦ (w (T-s))^2) (f' := fun s ↦ -2 * w (T-s) * d (T-s))
      (fun s hs ↦ by
        have hsT : 0 ≤ T-s := sub_nonneg.mpr hs.2
        convert ((hd (T-s) hsT).comp s
          ((hasDerivAt_id s).const_sub T)).pow 2 |>.hasDerivWithinAt using 1
        · rfl
        · dsimp
          ring)
      (fun s hs ↦ by nlinarith [hgrow (T-s) (sub_nonneg.mpr hs.2)])
    simp only [sub_self, sub_zero] at hcomp
    apply hcomp.trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hbound T hT))).mpr
      (hbound T hT)
  have hexp := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (show -(2*c) < 0 by linarith))
  have hle : (w 0)^2 ≤ 0 := ge_of_tendsto (by simpa using hexp.const_mul (R^2))
    ((eventually_ge_atTop 0).mono fun T hT ↦ hdec T hT)
  nlinarith [sq_nonneg (w 0)]

end Hilbert16
