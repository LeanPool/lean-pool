/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicOppositeLowerBayes
public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelRiskCompare
public import LeanPool.NoisyCubicShell.U1.CubicQuadrantOrdinaryRadius
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Cubic Opposite Panel Profile Join -/

@[expose] public section

namespace U1.N5
open Finset Filter U1.Chi U1.OpenFace Submodule
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem lowerFlip_read (R : ℕ) (hR : 0 < R) (i : OppositePanelIndex R) :
    oppositeLowerKeyFlip R hR (lowerPanelLabel R i) = if i = (0, 0) then 1 else 0 :=
  by
  by_cases hi : i = (0, 0)
  · subst i
    rw [ite_eq_left rfl]
    have h : lowerPanelLabel R (0, 0) = ⟨1, oppositeLower_one_mem R⟩ :=
      Subtype.ext (oppositeLower_cornerLabel R)
    rw [h, oppositeLowerKeyFlip_corner]
  · rw [ite_eq_right hi]
    have hi' : 0 < i.1.val + i.2.val := by
      by_contra! he
      apply hi
      exact Prod.ext (Fin.ext (by change _ = 0; omega)) (Fin.ext (by change _ = 0; omega))
    have h : (lowerPanelLabel R i : RF) ∈ puncturedLowerPanelSpan R :=
      subset_span (Set.mem_range_self (⟨i, hi'⟩ : PuncturedLowerPanelIndex R))
    exact oppositeLowerKeyFlip_punctured R hR _ h

private theorem lowerFlip_target (R : ℕ) (hR : 0 < R) :
    oppositeLowerKeyFlip R hR (lowerPanelCenter R + lowerPanelKey R) = 0 :=
  by
  have h :
    ((lowerPanelCenter R + lowerPanelKey R : lowerPanelSpan R) : RF) ∈
      puncturedLowerPanelSpan R :=
    by
    change oppositePanelNormalizedLabel R 0 + oppositePanelRatio ^ (2 * R) ∈ _
    rw [centerPanelNormalizedLabel]
    have he :
      oppositePanelRatio ^ R + oppositePanelRatio ^ (2 * R) =
        (oppositePanelRatio ^ R + 1) + (oppositePanelRatio ^ (2 * R) + 1) :=
      by
      rw [add_add_add_comm,
        show (1 : RF) + 1 = 0 by
          rw [← Nat.cast_one, ← Nat.cast_add]
          exact CharP.cast_eq_zero RF 2,
        add_zero]
    rw [he]
    exact add_mem (oppositeLower_x_mem R) (oppositeLower_y_mem R)
  exact oppositeLowerKeyFlip_punctured R hR _ h

theorem oppositePanelPhysicalRisk_quadrant_bound (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ D : ℝ,
      0 < D ∧
        ∀ R M : ℕ,
          3 * M < R →
            let e := (629856 * u) ^ M / (1 - 629856 * u)
            |oppositePanelPhysicalRisk R u hu hs δ - quadrantFullRisk u hu hs δ R| ≤
              e +
                selectedMagnetization u hu hs *
                  ((Fintype.card (OppositePanelIndex R) : ℝ) * e + D / (1 + (R : ℝ))) :=
  by
  obtain ⟨D, hD, hRate⟩ := upperPanelKey_error u hu hs δ hδ₀ hδ₁ 1
  refine ⟨D, hD, ?_⟩
  intro R M hM
  dsimp only
  have hR : 0 < R := by omega
  obtain ⟨estimate, he⟩ := hRate R
  simp only [pow_one] at he
  have hInd := oppositePanelCleanRisk_independent R hR M (by omega) u hu hs δ hδ₀.le hδ₁
  have hCenter := oppositePanelPhysicalRisk_transfer R M hM u hu hs δ hδ₀.le hδ₁
  have hLower :=
    oppositePanelIndependentRisk_compare R hR (oppositeLowerKeyFlip R hR)
      (oppositeLowerKeyFlip_key R hR) (lowerFlip_read R hR) (lowerFlip_target R hR) u hu hs δ
      hδ₀.le hδ₁ estimate
  have hm : 0 ≤ selectedMagnetization u hu hs := (selectedMagnetization_pos u hu hs).le
  have hFinite := lowerPanelOrientedRisk_eq R u hu hs δ hδ₀.le
  rw [oppositePanelRatio_pow_add_one_eq_truncatedDiagonal R (2 * R + 1) (by omega),
    oppositePanelRatio_pow_add_one_eq_truncatedDiagonal (2 * R) (2 * R + 1)
      (by omega)] at hFinite
  have hFull :
    quadrantFullRisk u hu hs δ R =
      (1 - selectedMagnetization u hu hs) / 2 +
        selectedMagnetization u hu hs * lowerPanelOrientedRisk R u hu hs δ :=
    by
    rw [hFinite, quadrantFullRisk, quadrantFullDecision]
    ring
  rw [hFull]
  let e := (629856 * u) ^ M / (1 - 629856 * u)
  let q := (1 - selectedMagnetization u hu hs) / 2
  let m := selectedMagnetization u hu hs
  let a := oppositePanelPhysicalRisk R u hu hs δ
  let b := oppositePanelCleanRisk R u hu hs δ
  let c := oppositePanelIndependentRisk R hR u hu hs δ
  let d := lowerPanelOrientedRisk R u hu hs δ
  change
    |a - (q + m * d)| ≤
      e + m * ((Fintype.card (OppositePanelIndex R) : ℝ) * e + D / (1 + (R : ℝ)))
  have hCD : |c - d| ≤ D / (1 + (R : ℝ)) :=
    (abs_of_nonneg (sub_nonneg.mpr hLower.1)).trans_le (hLower.2.trans he)
  have hBD : |b - d| ≤ (Fintype.card (OppositePanelIndex R) : ℝ) * e + D / (1 + (R : ℝ)) :=
    by
    have ht := abs_add_le (b - c) (c - d)
    rw [sub_add_sub_cancel] at ht
    exact ht.trans (add_le_add hInd hCD)
  have hmul := mul_le_mul_of_nonneg_left hBD hm
  have ha : a - (q + m * d) = (a - (q + m * b)) + m * (b - d) := by ring
  rw [ha]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hm]
  exact add_le_add hCenter hmul

/-- The exact two-panel physical Bayes risk approaches the literal
punctured-quadrant value using the actual key estimator. -/
theorem oppositePanelPhysicalRisk_sub_quadrantFullRisk_tendsto (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    Tendsto (fun R => oppositePanelPhysicalRisk R u hu hs δ - quadrantFullRisk u hu hs δ R)
      atTop (𝓝 0) :=
  by
  obtain ⟨D, hD, h⟩ := oppositePanelPhysicalRisk_quadrant_bound u hu hs δ hδ₀ hδ₁
  let ρ := 629856 * u
  let M (R : ℕ) := R / 4
  let m := selectedMagnetization u hu hs
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hm : 0 ≤ m := (selectedMagnetization_pos u hu hs).le
  have hM : Tendsto M atTop atTop := Nat.tendsto_div_const_atTop (n := 4) (by decide)
  have hE : Tendsto (fun R => ρ ^ (M R) / (1 - ρ)) atTop (𝓝 0) :=
    by
    have hE' := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ hs).comp hM).div_const (1 - ρ)
    simpa only [Function.comp_def, zero_div] using hE'
  have hPoly : Tendsto (fun R => 256 * ((M R : ℝ) ^ 2 * ρ ^ (M R)) / (1 - ρ)) atTop (𝓝 0) :=
    by
    have hPoly' :=
      (((tendsto_pow_const_mul_const_pow_of_lt_one 2 hρ hs).comp hM).const_mul 256).div_const
        (1 - ρ)
    simpa only [Function.comp_def, mul_zero, zero_div] using hPoly'
  have hDlim : Tendsto (fun R : ℕ => D / (1 + (R : ℝ))) atTop (𝓝 0) :=
    by
    have hh :=
      (tendsto_const_div_pow D 1 (by decide)).comp
        (tendsto_atTop.mpr fun a =>
          eventually_atTop.mpr ⟨a, fun b hb => show a ≤ b + 1 by omega⟩)
    simpa only [Function.comp_def, pow_one, Nat.cast_add, Nat.cast_one, add_comm] using hh
  have hmajor := hE.add ((hPoly.add hDlim).const_mul m)
  simp only [mul_zero, add_zero] at hmajor
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun R => norm_nonneg _) ?_ hmajor
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with R hR
  rw [Real.norm_eq_abs]
  refine (h R (M R) (by dsimp [M]; omega)).trans ?_
  have hn : 2 * R + 1 ≤ 16 * M R := by dsimp [M]; omega
  have hc : (Fintype.card (OppositePanelIndex R) : ℝ) ≤ 256 * (M R : ℝ) ^ 2 :=
    by
    change (Fintype.card (Fin (2 * R + 1) × Fin (2 * R + 1)) : ℝ) ≤ _
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hl : ((2 * R + 1 : ℕ) : ℝ) ≤ 16 * (M R : ℝ) := by exact_mod_cast hn
    have hn' : (0 : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) := by positivity
    nlinarith only [mul_le_mul hl hl hn' (by positivity : 0 ≤ 16 * (M R : ℝ))]
  refine add_le_add (le_refl _) ?_
  apply mul_le_mul_of_nonneg_left _ hm
  refine add_le_add ?_ (le_refl _)
  have hpos : 0 ≤ ρ ^ (M R) / (1 - ρ) := div_nonneg (pow_nonneg hρ _) (sub_pos.mpr hs).le
  calc
    _ ≤ (256 * (M R : ℝ) ^ 2) * (ρ ^ (M R) / (1 - ρ)) := mul_le_mul_of_nonneg_right hc hpos
    _ = _ := by ring

end
end U1.N5
