/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Symmetry
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Bounds
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Reciprocal
import LeanPool.FPPFluctuations.Lattice.ScSwap.Scale
import LeanPool.FPPFluctuations.Lattice.ScScale.Rough
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.Symm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing scales at the swapped lattice endpoint

Reciprocal comparison changes the slope, length comparison changes the time,
and the slope-shift bound absorbs the remaining rounding error.
-/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators
open CurvatureVariance FPPLattice

private theorem swap_scaleR_abs (μ : PtNorm 1)
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) (s t : ℝ) :
    scaleR μ s (|t|) = scaleR μ s t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht]
    simpa only [scaleRA_one] using scSwap_scaleRA_neg μ hrefl 1 s t

private theorem swap_rounding_slope {m n t : ℝ} (hm : 0 < m) (ht : 1 < |t|)
    (herr : |m - n * (|t|)| ≤ 1 / 2) :
    m * |n / m - 1 / (|t|)| ≤ 1 := by
  have ht₀ := zero_lt_one.trans ht
  have heq : n / m - 1 / |t| = -(m - n * (|t|)) / (m * |t|) := by
    field_simp
    ring
  rw [heq, abs_div, abs_neg, abs_of_pos (mul_pos hm ht₀)]
  have hcancel : m * (|m - n * (|t|)| / (m * |t|)) = |m - n * (|t|)| / |t| := by
    field_simp
  rw [hcancel]
  exact div_le_one_of_le₀ (herr.trans (by linarith only [ht])) ht₀.le

private theorem swap_scaleR_shift_bounded (μ : PtNorm 1) (K : ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ s t u : ℝ, 0 < s → |t| ≤ K → s * |u - t| ≤ 1 →
      scaleR μ s u ≤ D * scaleR μ s t := by
  obtain ⟨c, _, hc, _, hrough⟩ := scaleRA_rough_of_abs_le μ K
  obtain ⟨S, hS, hshift⟩ := scaleRA_shift μ
  refine ⟨max 1 (S * (1 + c⁻¹)), le_max_left .., ?_⟩
  intro s t u hs ht hd
  have hlow : c ≤ scaleR μ s t := by
    simpa only [scaleRA_one, one_pow, mul_one] using (hrough t ht 1 s le_rfl hs).1
  have hshift' : scaleR μ s u ≤ S * (scaleR μ s t + Real.sqrt (s * |u - t|)) := by
    simpa only [scaleRA_one, one_mul] using hshift t u 1 s zero_lt_one hs
  have hroot : Real.sqrt (s * |u - t|) ≤ 1 :=
    (Real.sqrt_le_sqrt hd).trans_eq Real.sqrt_one
  have hinv : 1 ≤ c⁻¹ * scaleR μ s t := by
    simpa only [inv_mul_cancel₀ hc.ne'] using mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hc.le)
  calc
    scaleR μ s u ≤ S * (scaleR μ s t + Real.sqrt (s * |u - t|)) := hshift'
    _ ≤ S * (scaleR μ s t + c⁻¹ * scaleR μ s t) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (hroot.trans hinv) _) hS.le
    _ = (S * (1 + c⁻¹)) * scaleR μ s t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (hc.le.trans hlow)

/-- The scales at the swapped endpoint (pl:2237, u:timeR, u:change). -/
theorem scaleR_swap_comparable (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 1 < |t| → |t| ≤ K → ∀ n : ℕ, 1 ≤ n →
      let m : ℕ := (round ((n : ℝ) * t)).natAbs
      scaleR μ m ((n : ℝ) / m) ≤ C * scaleR μ n t ∧ scaleR μ n t ≤ C * scaleR μ m ((n : ℝ) / m) :=
        by
  have hrefl := timeConstant_refl F P hP μ hμ
  obtain ⟨B, hB, hrec⟩ := envelopeB_reciprocal μ (timeConstant_swap F P hP μ hμ) hrefl
    (by norm_num : (0 : ℝ) < 1 / 10) K
  obtain ⟨D, hD, hshift⟩ := swap_scaleR_shift_bounded μ K
  let L := K + 1
  have hL : 1 ≤ L := by dsimp [L]; linarith only [hK]
  have hB₀ := zero_le_one.trans hB
  have hD₀ := zero_le_one.trans hD
  have hL₀ := zero_le_one.trans hL
  refine ⟨D * L * B, one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD hL) hB, ?_⟩
  intro t ht htK n hn
  dsimp only
  let m := (round ((n : ℝ) * t)).natAbs
  let u := (n : ℝ) / m
  let v := 1 / |t|
  have ⟨hnm, herr⟩ := swap_rounding_length hn ht
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnmR : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hn₀ := zero_lt_one.trans_le hnR
  have hm₀ := hn₀.trans_le hnmR
  have hu : |u| ≤ 1 := (swap_unit_chart F P hP ht hn).2.1
  have hv : |v| ≤ 1 := by
    rw [show v = (|t|)⁻¹ from one_div _, abs_of_nonneg (inv_nonneg.mpr (abs_nonneg t))]
    exact inv_le_one_of_one_le₀ ht.le
  have hd : (m : ℝ) * |u - v| ≤ 1 := swap_rounding_slope hm₀ ht herr
  have hdist : (m : ℝ) ≤ L * n := by
    change |(m : ℝ) - n * (|t|)| ≤ 1 / 2 at herr
    dsimp [L]
    linarith only [(abs_le.mp herr).2, hnR,
      mul_le_mul_of_nonneg_left htK hn₀.le]
  have hratio : (m : ℝ) / n ≤ L := (div_le_iff₀ hn₀).2 hdist
  have hroot : Real.sqrt ((m : ℝ) / n) ≤ L :=
    Real.sqrt_le_iff.mpr ⟨hL₀, hratio.trans (by nlinarith only [hL, sq_nonneg (L - 1)])⟩
  have htlo : 1 / K ≤ |(|t|)| := by
    rw [abs_abs, one_div]
    exact (inv_le_one_of_one_le₀ hK).trans ht.le
  have hrec' := hrec (|t|) htlo (by simpa only [abs_abs] using htK) 1 n zero_lt_one hnR
  have hforward : scaleR μ n t ≤ B * scaleR μ n v := by
    simpa only [scaleRA_one, swap_scaleR_abs μ hrefl] using hrec'.1
  have hreverse : scaleR μ n v ≤ B * scaleR μ n t := by
    simpa only [scaleRA_one, swap_scaleR_abs μ hrefl] using hrec'.2.1
  have htime : scaleR μ m v ≤ L * scaleR μ n v :=
    (scaleR_le_sqrt_mul μ hn₀ hnmR v).trans
      (mul_le_mul_of_nonneg_right hroot (Provider.scaleR_spec μ hn₀ v).1.le)
  have hmono : scaleR μ n v ≤ L * scaleR μ m v :=
    (scaleR_mono μ hn₀ hnmR v).trans (le_mul_of_one_le_left (Provider.scaleR_spec μ hm₀ v).1.le hL)
  have hshift₁ := hshift m v u hm₀ (hv.trans hK) hd
  have hshift₂ := hshift m u v hm₀ (hu.trans hK) (by rwa [abs_sub_comm])
  change scaleR μ m u ≤ _ ∧ scaleR μ n t ≤ _
  constructor
  · calc
      scaleR μ m u ≤ D * scaleR μ m v := hshift₁
      _ ≤ D * (L * scaleR μ n v) := mul_le_mul_of_nonneg_left htime hD₀
      _ ≤ D * (L * (B * scaleR μ n t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hreverse hL₀) hD₀
      _ = _ := by ring
  · calc
      scaleR μ n t ≤ B * scaleR μ n v := hforward
      _ ≤ B * (L * scaleR μ m v) := mul_le_mul_of_nonneg_left hmono hB₀
      _ ≤ B * (L * (D * scaleR μ m u)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hshift₂ hL₀) hB₀
      _ = _ := by ring

end FPPCurvature
