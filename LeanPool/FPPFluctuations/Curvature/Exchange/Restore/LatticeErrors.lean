/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Scale
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! The integer rounding and the optional displacement are small on the radius scale. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter CurvatureVariance FPPLattice
open scoped NNReal Topology

/-- At sufficiently large marked radii, both one lattice spacing and the option's displacement
are at most the prescribed fraction of the transverse scale. -/
theorem restore_mark_lattice_errors (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ η : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k,
      0 < scaleW μ r t ∧ 1 ≤ η * scaleW μ r t ∧ (respShift μ k t : ℝ) ≤ η * scaleW μ r t := by
  obtain ⟨c, hc, hg⟩ := scaleR_growth F hU P hP μ hμ 1 le_rfl
  have hg' (t : ℝ) (ht : |t| ≤ 1) (l s : ℝ) (hl : 1 ≤ l) (hls : l ≤ s) :
      c * (s / l) ^ (1 / 10 : ℝ) * scaleR μ l t ≤ scaleR μ s t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t :=
    ⟨(hg t ht l s hl hls).1, (hg t ht l s hl hls).2.2⟩
  have he : ∀ᶠ k : ℕ in atTop, c⁻¹ ≤ (k : ℝ) ^ (1 / 4 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [he, eventually_ge_atTop (1 : ℕ),
    sep_mark_polylog μ h₀ 1 0 η c hh₀ hh₀' one_pos hη hc hg'] with k hk hc₁ hpoly t ht r hr
  obtain ⟨_, hR, _, hscaled⟩ := hpoly t ht r hr
  simp only [Real.rpow_zero, one_mul] at hscaled
  have hkL : (k : ℝ) ≤ (k : ℝ) ^ 19 := by exact_mod_cast Nat.le_self_pow (by decide : 19 ≠ 0) k
  have hL₁ : 1 ≤ (k : ℝ) ^ 19 := (by exact_mod_cast hc₁ : (1 : ℝ) ≤ k).trans hkL
  have hpow : c⁻¹ ≤ ((k : ℝ) ^ 19) ^ (1 / 4 : ℝ) :=
    hk.trans (Real.rpow_le_rpow (Nat.cast_nonneg k) hkL (by norm_num))
  have hLQ : 1 ≤ scaleR μ ((k : ℝ) ^ 19) t := calc
    1 = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow hc.le
    _ ≤ _ := (hg t ht _ _ hL₁ le_rfl).2.2
  have hLw : 1 ≤ scaleW μ (k ^ 19 : ℕ) t := by
    simpa only [scaleW, Nat.cast_pow] using (one_le_pow₀ hLQ : 1 ≤ scaleR μ ((k : ℝ) ^ 19) t ^ 2)
  have hd : (respShift μ k t : ℝ) ≤ scaleW μ (k ^ 19 : ℕ) t := by
    simpa only [respShift, scaleW, Nat.cast_pow] using
      (Nat.floor_le (sq_nonneg (scaleR μ ((k : ℝ) ^ 19) t)))
  exact ⟨hR, hLw.trans hscaled, hd.trans hscaled⟩

end FPPCurvature
