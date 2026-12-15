/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Defs
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Penalty
import Mathlib.Tactic.Linarith

/-! A common Lipschitz and test-value bound for asymmetric penalties (pl:1100). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem upper_tight_asymm_constants {m p d δ Q w : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (hQ : 0 < Q) (hw : 0 < w) (hhalf : d / 2 ≤ Q / w) (hδr : 4 * δ ≤ Q / w)
    (hgap : |p| + Q / w ≤ m) :
    0 ≤ m - δ ∧ 0 < 4 * m / d + 1 ∧
      w / Q * (m + |p|) ≤ 4 * m / d + 1 ∧ w / Q * (2 * (m - δ)) ≤ 4 * m / d + 1 := by
  have hmδ : 0 ≤ m - δ := by linarith only [hδ, hδr, hgap, abs_nonneg p]
  have hm : 0 ≤ m := hδ.le.trans (sub_nonneg.mp hmδ)
  have hp : |p| ≤ m := by linarith only [hgap, (div_pos hQ hw).le]
  have hinv : w / Q ≤ 2 / d := by
    apply (div_le_div_iff₀ hQ hd).mpr
    have hh := (le_div_iff₀ hw).mp hhalf
    linarith only [hh]
  have hbase : w / Q * (2 * m) ≤ 4 * m / d + 1 := by
    have hh := mul_le_mul_of_nonneg_right hinv (show 0 ≤ 2 * m by positivity)
    linarith only [hh, show 2 / d * (2 * m) = 4 * m / d by ring]
  exact ⟨hmδ, by positivity,
    (mul_le_mul_of_nonneg_left (by linarith only [hp] : m + |p| ≤ 2 * m) (div_pos hw hQ).le).trans
      hbase,
    (mul_le_mul_of_nonneg_left (by linarith only [hδ] : 2 * (m - δ) ≤ 2 * m)
      (div_pos hw hQ).le).trans hbase⟩

end FPPCurvature
