/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScLargeLower.Cells
public import LeanPool.FPPFluctuations.Lattice.ScPair.Defs
public import LeanPool.FPPFluctuations.Lattice.Convex.Defs
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Reduced
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Shape, linear centering and pair weights for the short pieces and the remainder. -/

public section

namespace FPPLattice

open CurvatureVariance Filter Set
open scoped Topology

theorem scLargeLower_exists_slopeCost_lower (μ : PtNorm 1) :
    ∃ g : ℝ, 0 < g ∧ ∀ t : ℝ, |t| ≤ 2 → g ≤ slopeCost μ t := by
  have hc : Continuous (slopeCost μ) := by
    apply (LipschitzWith.of_dist_le' (K := μ.val (pt2 0 1)) _).continuous
    intro x y
    simpa only [Real.dist_eq] using abs_slopeCost_sub_le μ x y
  obtain ⟨t, _, ht⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (-2 : ℝ) 2).Nonempty from ⟨0, by norm_num⟩) hc.continuousOn
  refine ⟨slopeCost μ t, lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm ?_),
    fun s hs => ht (abs_le.mp hs)⟩
  intro h
  have he := congrArg (fun z : Pt 1 => z.fst) (μ.property _ h)
  exact one_ne_zero he

theorem scLargeLower_abs_support_le (μ : PtNorm 1) {t b : ℝ}
    (hb : ∀ s, slopeCost μ t + b * (s - t) ≤ slopeCost μ s) :
    |b| ≤ μ.val (pt2 0 1) := by
  have hp := hb (t + 1)
  have hm := hb (t - 1)
  have hp' := (le_abs_self _).trans (abs_slopeCost_sub_le μ (t + 1) t)
  have hm' := (le_abs_self _).trans (abs_slopeCost_sub_le μ (t - 1) t)
  rw [add_sub_cancel_left, abs_one, mul_one] at hp'
  rw [sub_sub_cancel_left, abs_neg, abs_one, mul_one] at hm'
  rw [add_sub_cancel_left, mul_one] at hp
  rw [sub_sub_cancel_left, mul_neg, mul_one] at hm
  exact abs_le.mpr ⟨by linarith only [hm, hm'], by linarith only [hp, hp']⟩

theorem scLargeLower_negative_linear (μ : PtNorm 1) {n t w Q b g L ε η Y D : ℝ}
    (hn : 0 < n) (hw : 0 < w) (_hQ : 0 < Q) (hg : 0 < g)
    (hη : 0 ≤ η) (_hY : 0 ≤ Y) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hg' : g ≤ slopeCost μ t) (hb : |b| ≤ L) (hw' : w ≤ ε * n) (hQ' : Q ≤ L * w)
    (hsmall : ε * (L * (Y + D)) ≤ η * g) {u : Vertex 1}
    (hr : scCoordR n u ≤ -η) (hy : |scCoordY t w u| ≤ Y) :
    scLinear μ t b u + Q * D ≤ 0 := by
  rw [scLargeLower_linear_chart μ b hn hw]
  have h₁ : n * scCoordR n u * slopeCost μ t ≤ -(n * (η * g)) := by
    have hr' := mul_le_mul_of_nonneg_right hr (show 0 ≤ slopeCost μ t by linarith only [hg, hg'])
    have hg'' := mul_le_mul_of_nonneg_left hg' hη
    have hh' : scCoordR n u * slopeCost μ t ≤ -(η * g) := hr'.trans (by linarith only [hg''])
    have hh := mul_le_mul_of_nonneg_left hh' hn.le
    linarith only [hh, show n * scCoordR n u * slopeCost μ t =
      n * (scCoordR n u * slopeCost μ t) by ring]
  have h₂ : b * w * scCoordY t w u ≤ w * (L * Y) := by
    calc
      _ = w * (b * scCoordY t w u) := by ring
      _ ≤ w * (|b| * |scCoordY t w u|) := by
        rw [← abs_mul]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) hw.le
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul hb hy (abs_nonneg _) hL) hw.le
  have h₃ := mul_le_mul_of_nonneg_right hQ' hD
  have h₄ := mul_le_mul_of_nonneg_right hw' (show 0 ≤ L * (Y + D) by positivity)
  have h₅ := mul_le_mul_of_nonneg_left hsmall hn.le
  linarith only [h₁, h₂, h₃, h₄, h₅,
    show w * (L * Y) + (L * w) * D = w * (L * (Y + D)) by ring,
    show (ε * n) * (L * (Y + D)) = n * (ε * (L * (Y + D))) by ring]

private theorem scLargeLower_scaled_le_neg_one (μ : PtNorm 1) {t u : ℝ} (hu : 0 < u)
    (hd : 0 < secondDiff μ t u) (z : ℝ) :
    -1 ≤ reducedSlopeCost μ t u z := by
  have hb := reducedSlopeCost_bounds μ hu hd
  by_cases h : |z| ≤ 1
  · have hh := (abs_le.mp (hb.2.2.2.1 z h)).1
    linarith only [h, hh]
  · have hh := hb.2.2.2.2.1 z (le_of_not_ge h)
    linarith only [abs_nonneg z, hh]

theorem scLargeLower_full_shape (μ : PtNorm 1) {t u δ h r y R Y : ℝ}
    (hu : 0 < u) (hd : 0 < secondDiff μ t u) (hδ : 0 < δ)
    (hh : h ≤ δ / 200) (hr : 0 < R) (hR : R ≤ 2 * δ)
    (her : |r - (R - δ / 10)| ≤ 2 * h) (heY : |y - Y| ≤ 2 * h)
    (hmin : δ / 20 ≤ R) (hfull : δ ≤ max |r| |y|) :
    δ / 10 - 12 * r + δ / 20 ≤ R * reducedSlopeCost μ t u (Y / R) := by
  have hrmin : -(δ / 20) - 2 * h ≤ r := by
    linarith only [(abs_le.mp her).1, hmin]
  by_cases hsmall : r ≤ δ / 3
  · have habs : |r| < δ := abs_lt.mpr ⟨by linarith only [hrmin, hh, hδ], by linarith only [hsmall,
    hδ]⟩
    have hy : δ ≤ |y| := (le_max_iff.mp hfull).resolve_left habs.not_ge
    have hY : δ - 2 * h ≤ |Y| := by
      have hh' := (abs_sub_abs_le_abs_sub y Y).trans heY
      linarith only [hy, hh']
    have hYR : R ≤ |Y| := by linarith only [(abs_le.mp her).1, hsmall, hY, hh, hδ]
    have h' : 1 ≤ |Y / R| := by
      rw [abs_div, abs_of_pos hr, le_div_iff₀ hr, one_mul]
      exact hYR
    have hs := (reducedSlopeCost_bounds μ hu hd).2.2.2.2.1 (Y / R) h'
    have hm := mul_le_mul_of_nonneg_left hs hr.le
    rw [abs_div, abs_of_pos hr, mul_comm R, div_mul_cancel₀ _ hr.ne'] at hm
    linarith only [hrmin, hh, hδ, hY, hm]
  · have hs := mul_le_mul_of_nonneg_left
      (scLargeLower_scaled_le_neg_one μ hu hd (Y / R)) hr.le
    linarith only [hs, lt_of_not_ge hsmall, hδ, hR]

theorem scLargeLower_remainder_shape (μ : PtNorm 1) {t u R Y : ℝ}
    (hu : 0 < u) (hd : 0 < secondDiff μ t u) (hR : 0 ≤ R) :
    -R ≤ R * reducedSlopeCost μ t u (Y / R) := by
  simpa only [mul_neg, mul_one] using
    mul_le_mul_of_nonneg_left (scLargeLower_scaled_le_neg_one μ hu hd (Y / R)) hR

theorem scLargeLower_short_weight {ρ δ R Y : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (hδ : 0 < δ) (hδ' : 2 * δ ≤ 1) (hR : 0 < R) (hR' : R ≤ 2 * δ)
    (hY : |Y| ≤ 2 * δ) :
    (δ / 20) ^ ρ + scPairWeight ρ R Y ≤ 5 * δ ^ ρ := by
  have hδ₁ : δ ≤ 1 := by linarith only [hδ, hδ']
  have hR₁ := hR'.trans hδ'
  have hex : 0 ≤ (1 - ρ) / 4 := by linarith only [hρ']
  have hm : R ^ ((1 - ρ) / 4) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hR.le hR₁ hex
  have hpow (α : ℝ) (ha : 0 ≤ α) (ha' : α ≤ 1) :
      (2 * δ) ^ α ≤ 2 * δ ^ α := by
    rw [Real.mul_rpow (by norm_num) hδ.le]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) ha') (Real.rpow_nonneg hδ.le _)
  have ha := Real.rpow_le_rpow (show 0 ≤ δ / 20 by positivity)
    (by linarith only [hδ] : δ / 20 ≤ δ) hρ.le
  have hr := (Real.rpow_le_rpow hR.le hR' hρ.le).trans (hpow ρ hρ.le (by linarith only [hρ']))
  have hy : Real.sqrt |Y| ≤ 2 * δ ^ ρ := by
    rw [Real.sqrt_eq_rpow]
    exact ((Real.rpow_le_rpow (abs_nonneg _) hY (by norm_num)).trans
      (hpow _ (by norm_num) (by norm_num))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ hρ'.le) (by norm_num))
  rw [scPairWeight, scTimeFactor, ite_eq_left hR₁, max_eq_left hm, one_mul]
  linarith only [ha, hr, hy]

theorem scLargeLower_long_weight {ρ L R Y : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (hL : 1 ≤ L) (hR : 0 ≤ R) (hR' : R ≤ L) (hY : |Y| ≤ L) :
    1 ^ ρ + scPairWeight ρ R Y ≤ 3 * L ^ (1 - ρ / 2) := by
  let γ := 1 - ρ / 2
  have hγ : 0 ≤ γ := by dsimp [γ]; linarith only [hρ']
  have he : 0 ≤ (1 - ρ) / 4 := by linarith only [hρ']
  have hone (α : ℝ) (ha : 0 ≤ α) : 1 ≤ L ^ α := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hL ha
  have hr : scTimeFactor ρ R ≤ L ^ γ := by
    unfold scTimeFactor
    split
    · exact (Real.rpow_le_rpow hR hR' hρ.le).trans
        (Real.rpow_le_rpow_of_exponent_le hL (by dsimp [γ]; linarith only [hρ']))
    · exact Real.rpow_le_rpow hR hR' hγ
  have hy : max 1 (R ^ ((1 - ρ) / 4)) * Real.sqrt |Y| ≤ L ^ γ := by
    rw [Real.sqrt_eq_rpow]
    refine (mul_le_mul (max_le (hone _ he) (Real.rpow_le_rpow hR hR' he))
      (Real.rpow_le_rpow (abs_nonneg _) hY (by norm_num)) (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (zero_le_one.trans hL) _)).trans ?_
    rw [← Real.rpow_add (zero_lt_one.trans_le hL)]
    exact Real.rpow_le_rpow_of_exponent_le hL (by dsimp [γ]; linarith only [hρ'])
  rw [Real.one_rpow, scPairWeight]
  linarith only [hr, hy, hone γ hγ]

end FPPLattice
