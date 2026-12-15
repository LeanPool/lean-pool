/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Scale
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Scale comparisons for the errors in localization and the prescribed-site walks (pl:4869–4876).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- At marked radii, both the short-option allowance and the approaching-walk errors
are eventually smaller than any fixed fraction of their respective radius scales. -/
theorem splice_mark_bounds (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ B₀ Cpl Bpl η : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (hCpl : 0 < Cpl) (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, 2 ≤ k ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k,
      0 < scaleR μ r t ∧ 0 < scaleW μ r t ∧
      4 * lagWindow μ t B₀ (k ^ 20) (k ^ 19) ≤ η * scaleR μ r t ∧
      Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleR μ (k ^ 19 : ℕ) t ≤ η * scaleR μ r t ∧
      Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleW μ (k ^ 19 : ℕ) t ≤ η * scaleW μ r t ∧
      ((k : ℝ) ^ 19) / r ≤ η ∧
      ∀ (m d : ℕ) (o : Site), o ∈ siteSet h₀ (k ^ 20) (k ^ 19) d m →
        8 * r ≤ (o.1 : ℝ) * ((k : ℝ) ^ 19) ∧
        (o.1 : ℝ) * ((k : ℝ) ^ 19) + 8 * r ≤ (m : ℝ) * ((k : ℝ) ^ 19) := by
  obtain ⟨c, hc, hg⟩ := scaleR_growth F hU P hP μ hμ 1 le_rfl
  have hg' (t : ℝ) (ht : |t| ≤ 1) (l s : ℝ) (hl : 1 ≤ l) (hls : l ≤ s) :
      c * (s / l) ^ (1 / 10 : ℝ) * scaleR μ l t ≤ scaleR μ s t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t :=
    ⟨(hg t ht l s hl hls).1, (hg t ht l s hl hls).2.2⟩
  filter_upwards [sep_mark_polylog μ h₀ 4 B₀ η c hh₀ hh₀' (by norm_num) hη hc hg',
    sep_mark_polylog μ h₀ Cpl Bpl η c hh₀ hh₀' hCpl hη hc hg',
    sep_mark_window h₀ 1 η hh₀ hh₀' one_pos hη] with k hlag hpoly ⟨hk, hmark⟩
  refine ⟨hk, fun t ht r hr => ?_⟩
  obtain ⟨hQ, hW, hlag, _⟩ := hlag t ht r hr
  obtain ⟨_, _, hslack, hoffset⟩ := hpoly t ht r hr
  obtain ⟨_, hratio, _, hsite⟩ := hmark r hr
  exact ⟨hQ, hW, by simpa only [lagWindow, Nat.cast_pow, mul_assoc] using hlag,
    hslack, hoffset, hratio, hsite⟩

private theorem splice_small_power {C β η : ℝ} (hC : 0 < C) (hβ : 0 < β) (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 3 * a → C * x ^ β ≤ η := by
  let a := (η / C) ^ β⁻¹ / 3
  have hbase : 0 < η / C := div_pos hη hC
  refine ⟨a, div_pos (Real.rpow_pos_of_pos hbase _) (by norm_num), ?_⟩
  intro x hx hxa
  have hb : 3 * a = (η / C) ^ β⁻¹ := by dsimp [a]; ring
  calc
    C * x ^ β ≤ C * ((η / C) ^ β⁻¹) ^ β := by rw [hb] at hxa; gcongr
    _ = η := by
      rw [← Real.rpow_mul hbase.le, inv_mul_cancel₀ hβ.ne', Real.rpow_one,
        mul_div_cancel₀ _ hC.ne']

/-- Choose the window-width threshold before the hole threshold. The error bounds apply
simultaneously to the upper competitor and to restoration. -/
theorem splice_error_thresholds {C β Cr βr ξ : ℝ}
    (hC : 0 < C) (hβ : 0 < β) (hCr : 0 < Cr) (hβr : 0 < βr) (hξ : 0 < ξ) :
    ∃ bbar : ℝ, 0 < bbar ∧ ∀ b : ℝ, 0 < b → b ≤ bbar →
      C * b ^ β ≤ ξ / 10 ∧
      ∀ ξ' : ℝ, 0 < ξ' → ∃ a : ℝ, 0 < a ∧
        a ≤ min (min ξ ξ') (min b 1) / 20 ∧
        ∀ x : ℝ, 0 ≤ x → x ≤ 3 * a → C * x ^ β ≤ min (min ξ ξ') (min b 1) / 20 ∧
          Cr * x ^ βr ≤ min (min ξ ξ') (min b 1) / 20 := by
  obtain ⟨s, hs, hsbound⟩ := splice_small_power hC hβ (show 0 < ξ / 10 by positivity)
  refine ⟨s, hs, fun b hb hbs => ⟨hsbound b hb.le (by linarith), ?_⟩⟩
  intro ξ' hξ'
  let η := min (min ξ ξ') (min b 1) / 20
  have hη : 0 < η := div_pos (lt_min (lt_min hξ hξ') (lt_min hb one_pos)) (by norm_num)
  obtain ⟨u, hu, hub⟩ := splice_small_power hC hβ hη
  obtain ⟨v, hv, hvb⟩ := splice_small_power hCr hβr hη
  refine ⟨min η (min u v), lt_min hη (lt_min hu hv), min_le_left .., ?_⟩
  intro x hx hxa
  have hau : min η (min u v) ≤ u := (min_le_right ..).trans (min_le_left ..)
  have hav : min η (min u v) ≤ v := (min_le_right ..).trans (min_le_right ..)
  exact ⟨hub x hx (by linarith), hvb x hx (by linarith)⟩

end FPPCurvature
