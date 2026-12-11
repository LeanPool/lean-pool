/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.ActualWeightedRoofCuts
import Mathlib.Analysis.Convex.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Actual Equal Weight Reduction -/

public section
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace C181Broader

private theorem low_weight_inc {d : ℕ} {X Y : Set ((Fin d → ℝ) × ℝ)} (yv : Convex ℝ Y)
    {a : ℝ} (ap : 0 < a) (below : a < 1 / 2) :
    (2 * a) • ((1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y) + (1 - 2 * a) • Y ⊆ a • X + (1 - a) • Y := by
  rintro _ ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
  have nonneg : 0 ≤ 1 - 2 * a := by linarith only [below]
  obtain ⟨w, hw, id⟩ := yv.exists_mem_add_smul_eq hy hz ap.le nonneg
  rw [show a + (1 - 2 * a) = 1 - a by ring] at id
  refine ⟨a • x, ⟨x, hx, rfl⟩, (1 - a) • w, ⟨w, hw, rfl⟩, ?_⟩
  change a • x + (1 - a) • w = (2 * a) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) + (1 - 2 * a) • z
  rw [id, smul_add, smul_smul, smul_smul, show 2 * a * (1 / 2) = a by ring, add_assoc]

private theorem low_weight_reduction {d : ℕ} (X Y M : Set ((Fin d → ℝ) × ℝ))
    (xc : IsCompact X) (yc : IsCompact Y) (mc : IsCompact M) (yv : Convex ℝ Y)
    (ox : volume.real X = 1) (oy : volume.real Y = 1) (om : volume.real M = 1)
    {a : ℝ} (ap : 0 < a) (below : a ≤ 1 / 2) (inc : a • X + (1 - a) • Y ⊆ M) :
    volume.real ((1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y) = 1 := by
  let H := (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y
  let r := ((d : ℝ) + 1)⁻¹
  have rp : 0 < r := by dsimp only [r];positivity
  have hc : IsCompact H := (xc.smul _).add (yc.smul _)
  have weak := actual_weighted_roof_volume_BM (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    X Y H xc yc hc (by change 0 < volume.real X;rw [ox];exact zero_lt_one)
    (by change 0 < volume.real Y;rw [oy];exact zero_lt_one) (fun _ h => h)
  change (1 / 2 : ℝ) * (volume.real X) ^ r + (1 / 2 : ℝ) * (volume.real Y) ^ r ≤
    (volume.real H) ^ r at weak
  rw [ox, oy, Real.one_rpow] at weak
  have lower : 1 ≤ (volume.real H) ^ r := by linarith only [weak]
  have upper : (volume.real H) ^ r ≤ 1 := by
    rcases eq_or_lt_of_le below with eq|lt
    · subst a
      have sub : H ⊆ M := by simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] using inc
      have u : volume.real H ≤ volume.real M := ENNReal.toReal_mono mc.measure_ne_top
        (measure_mono sub)
      have z : volume.real H ≤ 1 := u.trans_eq om
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (x := volume.real H) (y := 1) (show
        0 ≤ volume.real H from ENNReal.toReal_nonneg) z rp.le
    · have hpos : 0 < volume.real H := by
        by_contra! bad
        rw [le_antisymm bad ENNReal.toReal_nonneg, Real.zero_rpow rp.ne'] at lower
        exact zero_lt_one.not_ge lower
      have pos : 0 < 1 - 2 * a := by linarith only [lt]
      have r2 := actual_weighted_roof_volume_BM (2 * a) (1 - 2 * a) (by positivity) pos
        H Y M hc yc mc hpos (by change 0 < volume.real Y;rw [oy];exact zero_lt_one)
        ((low_weight_inc yv ap lt).trans inc)
      change (2 * a) * (volume.real H) ^ r + (1 - 2 * a) * (volume.real Y) ^ r ≤
        (volume.real M) ^ r at r2
      rw [oy, om, Real.one_rpow] at r2
      by_contra! hi
      have extra := mul_pos ap (sub_pos.mpr hi)
      linarith only [extra, r2]
  change volume.real H = 1
  apply (Real.rpow_left_inj (x := volume.real H) (y := 1)
    ENNReal.toReal_nonneg zero_le_one rp.ne').mp
  rw [Real.one_rpow]
  exact le_antisymm upper lower

/-- Positive mixing at ANY nontrivial weight, when all three true bodies have
unit volume, forces the true midpoint to have unit volume as well. -/
theorem unit_roof_midpoint_eq_one_of_weighted {d : ℕ} (X Y M : Set ((Fin d → ℝ) × ℝ))
    (xc : IsCompact X) (yc : IsCompact Y) (mc : IsCompact M) (xv : Convex ℝ X) (yv : Convex ℝ Y)
    (ox : volume.real X = 1) (oy : volume.real Y = 1) (om : volume.real M = 1)
    {a b : ℝ} (ap : 0 < a) (bp : 0 < b) (total : a + b = 1) (inc : a • X + b • Y ⊆ M) :
    volume.real ((1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y) = 1 := by
  by_cases small : a ≤ 1 / 2
  · exact low_weight_reduction X Y M xc yc mc yv ox oy om ap small
      (by rwa [show 1 - a = b by linarith only [total]])
  · rw [add_comm]
    have bSmall : b ≤ 1 / 2 := by linarith only [total, not_le.mp small]
    apply low_weight_reduction Y X M yc xc mc xv oy ox om bp bSmall
    rwa [show 1 - b = a by linarith only [total], add_comm]

end C181Broader
