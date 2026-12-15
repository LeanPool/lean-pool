/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Cuts
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Grid
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.LatticeErrors
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Scale
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import Mathlib.Tactic.Linarith

/-! The marked-radius cutoff for the restoration scales and cut divisibility. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter CurvatureVariance FPPLattice
open scoped NNReal Topology

/-- At every sufficiently large marked radius the scale and divisibility conditions for the
restoration hold simultaneously. -/
theorem restore_radius_schedule (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ h η ηo Bsmall B Cpl Bpl : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (hh : 0 < h) (hh16 : h < 1 / 16) (hη : 0 < η) (hηo : 0 < ηo)
    (hBsmall : 2 ≤ Bsmall) (hBB : Bsmall ≤ B) (hCpl : 0 < Cpl)
    (hdyad : ∃ j : ℕ, h = (2 : ℝ)⁻¹ ^ j) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k,
      1 ≤ k ^ 19 ∧ 0 < (r : ℝ) ∧ ((k : ℝ) ^ 19) ≤ r ∧
      ((k ^ 19 : ℕ) : ℝ) / r ≤ min h (min η ηo) ∧
      r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * Bsmall) ∧
      r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) ∧
      r ≤ 4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ) ∧
      (∀ (m d : ℕ) (o : Site), o ∈ siteSet h₀ (k ^ 20) (k ^ 19) d m →
        8 * r ≤ (o.1 : ℝ) * (k ^ 19 : ℕ) ∧ (o.1 : ℝ) * (k ^ 19 : ℕ) + 8 * r ≤ (m : ℝ) * (k ^ 19 :
        ℕ)) ∧
      0 < scaleR μ r t ∧ 0 < scaleW μ r t ∧
      1 ≤ h * scaleW μ r t ∧ (respShift μ k t : ℝ) ≤ h * scaleW μ r t ∧
      Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleR μ (k ^ 19 : ℕ) t ≤ scaleR μ r t ∧
      Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleW μ (k ^ 19 : ℕ) t ≤ scaleW μ r t ∧
      ∃ s s₁₆ q : ℕ, 0 < s ∧ (r : ℝ) = 2 * s * (k ^ 19 : ℕ) ∧ (r : ℝ) = 16 * s₁₆ * (k ^ 19 : ℕ) ∧
        h * r = (2 : ℝ) ^ q * (k ^ 19 : ℕ) ∧
        h * r = ((2 ^ q : ℕ) : ℝ) * (k ^ 19 : ℕ) ∧ h * r = (((2 : ℤ) ^ q : ℤ) : ℝ) * (k ^ 19 : ℕ) :=
        by
  have hB := zero_lt_two.trans_le (hBsmall.trans hBB)
  obtain ⟨j, hj⟩ := hdyad
  obtain ⟨kd, hd⟩ := restore_mark_dyadic_offsets h₀ hh₀ hh₀' j
  obtain ⟨kw, hw⟩ := eventually_atTop.1
    (sep_mark_window h₀ B (min h (min η ηo)) hh₀ hh₀' hB (lt_min hh (lt_min hη hηo)))
  obtain ⟨c, hc, hg⟩ := scaleR_growth F hU P hP μ hμ 1 le_rfl
  have hg' (t : ℝ) (ht : |t| ≤ 1) (l s : ℝ) (hl : 1 ≤ l) (hls : l ≤ s) :
      c * (s / l) ^ (1 / 10 : ℝ) * scaleR μ l t ≤ scaleR μ s t ∧ c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t
      :=
    ⟨(hg t ht l s hl hls).1, (hg t ht l s hl hls).2.2⟩
  obtain ⟨kp, hp⟩ := eventually_atTop.1 (sep_mark_polylog μ h₀ Cpl Bpl h c hh₀ hh₀' hCpl hh hc hg')
  obtain ⟨ks, hs⟩ := eventually_atTop.1 (restore_mark_lattice_errors F hU P hP μ hμ h₀ h hh₀ hh₀'
  hh)
  obtain ⟨kg, hg⟩ := restore_mark_sixteenth h₀ hh₀ hh₀'
  refine ⟨max kd (max kw (max kp (max ks kg))), ?_⟩
  intro k hk t ht r hr
  obtain ⟨hk₂, hw'⟩ := hw k (by omega)
  obtain ⟨hLr, hratio, hrN, hsites⟩ := hw' r hr
  obtain ⟨hQ, hW, hslack, hoffset⟩ := hp k (by omega) t ht r hr
  obtain ⟨_, hunit, hshift⟩ := hs k (by omega) t ht r hr
  obtain ⟨s, q, hrs, hqs⟩ := hd k (by omega) r hr
  obtain ⟨s₁₆, _, hgrid⟩ := hg k (by omega) r hr
  have hL : 1 ≤ k ^ 19 := Nat.one_le_pow _ _ (by omega)
  have hL₀ : (0 : ℝ) < (k ^ 19 : ℕ) := by exact_mod_cast hL
  have hr₀ : 0 < (r : ℝ) := hL₀.trans_le (by simpa only [Nat.cast_pow] using hLr)
  have hs₀ : 0 < s := by
    by_contra! h
    have hs : s = 0 := by omega
    simp only [hs, Nat.cast_zero, mul_zero, zero_mul] at hrs
    exact hr₀.ne' hrs
  have hN : 0 ≤ 4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ) := by positivity
  have hrSmall : (r : ℝ) ≤ 4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ) / (2 * Bsmall) :=
    hrN.trans (div_le_div_of_nonneg_left hN (by linarith only [hBsmall]) (by linarith only [hBB]))
  have hrBig := hrN.trans (div_le_self hN (by linarith only [hBsmall, hBB]))
  have hqs' : h * r = (2 : ℝ) ^ q * (k ^ 19 : ℕ) := by simpa only [hj] using hqs
  refine ⟨hL, hr₀, hLr, ?_, hrSmall, hrN, hrBig, ?_, hQ, hW, hunit, hshift,
    hslack.trans (mul_le_of_le_one_left hQ.le (by linarith only [hh16])),
    hoffset.trans (mul_le_of_le_one_left hW.le (by linarith only [hh16])),
    s, s₁₆, q, hs₀, hrs, ?_, hqs', ?_, ?_⟩
  · simpa only [Nat.cast_pow] using hratio
  · intro m d o ho
    simpa only [Nat.cast_pow] using hsites m d o ho
  · exact_mod_cast hgrid
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hqs'
  · simpa only [Int.cast_pow, Int.cast_ofNat] using hqs'

end FPPCurvature
