/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Common.Basic

/-!
# The 84 triangle areas of the optimal configuration

One lemma for each triangle `i < j < k` of `optimalConfiguration`: its doubled signed area is at
least `2 A₀` or at most `-2 A₀`, with `A₀ = (9√65 - 55)/320`. Each signed area is `a + b√65`
with rational `a, b`, so it is decided by `√65 ∈ (8.0622, 8.0623)`. Equality holds for the
eleven triangles ABC, ABH, ADO, AGH, BEO, CFO, CGO, DEF, DHO, EFG, FGH.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Nine.Construction

theorem sqrt65_sq : Real.sqrt 65 ^ 2 = 65 := Real.sq_sqrt (by norm_num)

theorem sqrt65_gt : (8.0622 : ℝ) < Real.sqrt 65 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt65_lt : Real.sqrt 65 < 8.0623 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem area_ABC :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 1)
      (optimalConfiguration 2) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_ABD :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 1)
      (optimalConfiguration 3) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_ABE :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 1)
      (optimalConfiguration 4) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_ABF :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 1)
      (optimalConfiguration 5) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_ABG :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 1)
      (optimalConfiguration 6) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_ABH :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 1)
      (optimalConfiguration 7) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_ABO :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 1)
      (optimalConfiguration 8) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_ACD :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 2)
      (optimalConfiguration 3) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_ACE :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 2)
      (optimalConfiguration 4) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_ACF :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 2)
      (optimalConfiguration 5) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_ACG :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 2)
      (optimalConfiguration 6) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_ACH :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 2)
      (optimalConfiguration 7) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_ACO :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 2)
      (optimalConfiguration 8) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_ADE :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 3)
      (optimalConfiguration 4) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_ADF :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 3)
      (optimalConfiguration 5) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_ADG :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 3)
      (optimalConfiguration 6) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_ADH :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 3)
      (optimalConfiguration 7) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_ADO :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 3)
      (optimalConfiguration 8) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_AEF :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 4)
      (optimalConfiguration 5) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_AEG :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 4)
      (optimalConfiguration 6) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_AEH :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 4)
      (optimalConfiguration 7) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_AEO :
    sarea (optimalConfiguration 0) (optimalConfiguration 4)
      (optimalConfiguration 8) ≤ -(2 * ((9 * Real.sqrt 65 - 55) / 320)) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_AFG :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 5)
      (optimalConfiguration 6) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_AFH :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 5)
      (optimalConfiguration 7) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_AFO :
    sarea (optimalConfiguration 0) (optimalConfiguration 5)
      (optimalConfiguration 8) ≤ -(2 * ((9 * Real.sqrt 65 - 55) / 320)) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_AGH :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 0) (optimalConfiguration 6)
      (optimalConfiguration 7) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_AGO :
    sarea (optimalConfiguration 0) (optimalConfiguration 6)
      (optimalConfiguration 8) ≤ -(2 * ((9 * Real.sqrt 65 - 55) / 320)) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_AHO :
    sarea (optimalConfiguration 0) (optimalConfiguration 7)
      (optimalConfiguration 8) ≤ -(2 * ((9 * Real.sqrt 65 - 55) / 320)) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_BCD :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 1) (optimalConfiguration 2)
      (optimalConfiguration 3) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_BCE :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 1) (optimalConfiguration 2)
      (optimalConfiguration 4) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_BCF :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 1) (optimalConfiguration 2)
      (optimalConfiguration 5) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_BCG :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 1) (optimalConfiguration 2)
      (optimalConfiguration 6) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_BCH :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 1) (optimalConfiguration 2)
      (optimalConfiguration 7) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_BCO :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 1) (optimalConfiguration 2)
      (optimalConfiguration 8) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_BDE :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 1) (optimalConfiguration 3)
      (optimalConfiguration 4) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_BDF :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 1) (optimalConfiguration 3)
      (optimalConfiguration 5) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_BDG :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 1) (optimalConfiguration 3)
      (optimalConfiguration 6) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_BDH :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 1) (optimalConfiguration 3)
      (optimalConfiguration 7) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_BDO :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 1) (optimalConfiguration 3)
      (optimalConfiguration 8) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_BEF :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 1) (optimalConfiguration 4)
      (optimalConfiguration 5) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_BEG :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 1) (optimalConfiguration 4)
      (optimalConfiguration 6) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_BEH :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 1) (optimalConfiguration 4)
      (optimalConfiguration 7) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_BEO :
    sarea (optimalConfiguration 1) (optimalConfiguration 4)
      (optimalConfiguration 8) ≤ -(2 * ((9 * Real.sqrt 65 - 55) / 320)) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_BFG :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 1) (optimalConfiguration 5)
      (optimalConfiguration 6) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_BFH :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 1) (optimalConfiguration 5)
      (optimalConfiguration 7) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_BFO :
    sarea (optimalConfiguration 1) (optimalConfiguration 5)
      (optimalConfiguration 8) ≤ -(2 * ((9 * Real.sqrt 65 - 55) / 320)) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_BGH :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 1) (optimalConfiguration 6)
      (optimalConfiguration 7) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_BGO :
    sarea (optimalConfiguration 1) (optimalConfiguration 6)
      (optimalConfiguration 8) ≤ -(2 * ((9 * Real.sqrt 65 - 55) / 320)) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_BHO :
    sarea (optimalConfiguration 1) (optimalConfiguration 7)
      (optimalConfiguration 8) ≤ -(2 * ((9 * Real.sqrt 65 - 55) / 320)) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_CDE :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 2) (optimalConfiguration 3)
      (optimalConfiguration 4) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_CDF :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 2) (optimalConfiguration 3)
      (optimalConfiguration 5) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_CDG :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 2) (optimalConfiguration 3)
      (optimalConfiguration 6) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_CDH :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 2) (optimalConfiguration 3)
      (optimalConfiguration 7) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_CDO :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 2) (optimalConfiguration 3)
      (optimalConfiguration 8) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_CEF :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 2) (optimalConfiguration 4)
      (optimalConfiguration 5) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_CEG :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 2) (optimalConfiguration 4)
      (optimalConfiguration 6) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_CEH :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 2) (optimalConfiguration 4)
      (optimalConfiguration 7) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_CEO :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 2) (optimalConfiguration 4)
      (optimalConfiguration 8) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_CFG :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 2) (optimalConfiguration 5)
      (optimalConfiguration 6) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_CFH :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 2) (optimalConfiguration 5)
      (optimalConfiguration 7) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_CFO :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 2) (optimalConfiguration 5)
      (optimalConfiguration 8) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_CGH :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 2) (optimalConfiguration 6)
      (optimalConfiguration 7) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_CGO :
    sarea (optimalConfiguration 2) (optimalConfiguration 6)
      (optimalConfiguration 8) ≤ -(2 * ((9 * Real.sqrt 65 - 55) / 320)) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_CHO :
    sarea (optimalConfiguration 2) (optimalConfiguration 7)
      (optimalConfiguration 8) ≤ -(2 * ((9 * Real.sqrt 65 - 55) / 320)) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_DEF :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 3) (optimalConfiguration 4)
      (optimalConfiguration 5) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_DEG :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 3) (optimalConfiguration 4)
      (optimalConfiguration 6) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_DEH :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 3) (optimalConfiguration 4)
      (optimalConfiguration 7) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_DEO :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 3) (optimalConfiguration 4)
      (optimalConfiguration 8) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_DFG :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 3) (optimalConfiguration 5)
      (optimalConfiguration 6) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_DFH :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 3) (optimalConfiguration 5)
      (optimalConfiguration 7) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_DFO :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 3) (optimalConfiguration 5)
      (optimalConfiguration 8) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_DGH :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 3) (optimalConfiguration 6)
      (optimalConfiguration 7) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_DGO :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 3) (optimalConfiguration 6)
      (optimalConfiguration 8) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_DHO :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 3) (optimalConfiguration 7)
      (optimalConfiguration 8) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_EFG :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 4) (optimalConfiguration 5)
      (optimalConfiguration 6) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_EFH :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 4) (optimalConfiguration 5)
      (optimalConfiguration 7) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_EFO :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 4) (optimalConfiguration 5)
      (optimalConfiguration 8) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_EGH :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 4) (optimalConfiguration 6)
      (optimalConfiguration 7) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_EGO :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 4) (optimalConfiguration 6)
      (optimalConfiguration 8) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_EHO :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 4) (optimalConfiguration 7)
      (optimalConfiguration 8) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_FGH :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 5) (optimalConfiguration 6)
      (optimalConfiguration 7) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_FGO :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 5) (optimalConfiguration 6)
      (optimalConfiguration 8) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_FHO :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 5) (optimalConfiguration 7)
      (optimalConfiguration 8) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

theorem area_GHO :
    2 * ((9 * Real.sqrt 65 - 55) / 320) ≤ sarea (optimalConfiguration 6) (optimalConfiguration 7)
      (optimalConfiguration 8) := by
  simp only [optimalConfiguration, sarea, p₀, Matrix.cons_val]
  nlinarith [sqrt65_sq, sqrt65_gt, sqrt65_lt]

/-- Every triangle of the optimal configuration has area at least `A₀`. -/
theorem le_area (i j k : Fin 9) (hij : i < j) (hjk : j < k) :
    (9 * Real.sqrt 65 - 55) / 320 ≤
      triangleArea (optimalConfiguration i) (optimalConfiguration j) (optimalConfiguration k) := by
  have hA : (0 : ℝ) < (9 * Real.sqrt 65 - 55) / 320 := by linarith [sqrt65_gt]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    try (first | (exact absurd hij (by decide)) | (exact absurd hjk (by decide)))
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_ABC)).2 area_ABC
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_ABD)).2 area_ABD
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_ABE)).2 area_ABE
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_ABF)).2 area_ABF
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_ABG)).2 area_ABG
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_ABH)).2 area_ABH
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_ABO)).2 area_ABO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_ACD)).2 area_ACD
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_ACE)).2 area_ACE
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_ACF)).2 area_ACF
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_ACG)).2 area_ACG
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_ACH)).2 area_ACH
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_ACO)).2 area_ACO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_ADE)).2 area_ADE
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_ADF)).2 area_ADF
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_ADG)).2 area_ADG
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_ADH)).2 area_ADH
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_ADO)).2 area_ADO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_AEF)).2 area_AEF
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_AEG)).2 area_AEG
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_AEH)).2 area_AEH
  · exact (le_triangleArea_of_neg hA (lt_of_le_of_lt area_AEO (by linarith [hA]))).2 area_AEO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_AFG)).2 area_AFG
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_AFH)).2 area_AFH
  · exact (le_triangleArea_of_neg hA (lt_of_le_of_lt area_AFO (by linarith [hA]))).2 area_AFO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_AGH)).2 area_AGH
  · exact (le_triangleArea_of_neg hA (lt_of_le_of_lt area_AGO (by linarith [hA]))).2 area_AGO
  · exact (le_triangleArea_of_neg hA (lt_of_le_of_lt area_AHO (by linarith [hA]))).2 area_AHO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_BCD)).2 area_BCD
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_BCE)).2 area_BCE
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_BCF)).2 area_BCF
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_BCG)).2 area_BCG
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_BCH)).2 area_BCH
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_BCO)).2 area_BCO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_BDE)).2 area_BDE
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_BDF)).2 area_BDF
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_BDG)).2 area_BDG
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_BDH)).2 area_BDH
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_BDO)).2 area_BDO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_BEF)).2 area_BEF
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_BEG)).2 area_BEG
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_BEH)).2 area_BEH
  · exact (le_triangleArea_of_neg hA (lt_of_le_of_lt area_BEO (by linarith [hA]))).2 area_BEO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_BFG)).2 area_BFG
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_BFH)).2 area_BFH
  · exact (le_triangleArea_of_neg hA (lt_of_le_of_lt area_BFO (by linarith [hA]))).2 area_BFO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_BGH)).2 area_BGH
  · exact (le_triangleArea_of_neg hA (lt_of_le_of_lt area_BGO (by linarith [hA]))).2 area_BGO
  · exact (le_triangleArea_of_neg hA (lt_of_le_of_lt area_BHO (by linarith [hA]))).2 area_BHO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_CDE)).2 area_CDE
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_CDF)).2 area_CDF
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_CDG)).2 area_CDG
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_CDH)).2 area_CDH
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_CDO)).2 area_CDO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_CEF)).2 area_CEF
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_CEG)).2 area_CEG
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_CEH)).2 area_CEH
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_CEO)).2 area_CEO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_CFG)).2 area_CFG
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_CFH)).2 area_CFH
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_CFO)).2 area_CFO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_CGH)).2 area_CGH
  · exact (le_triangleArea_of_neg hA (lt_of_le_of_lt area_CGO (by linarith [hA]))).2 area_CGO
  · exact (le_triangleArea_of_neg hA (lt_of_le_of_lt area_CHO (by linarith [hA]))).2 area_CHO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_DEF)).2 area_DEF
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_DEG)).2 area_DEG
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_DEH)).2 area_DEH
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_DEO)).2 area_DEO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_DFG)).2 area_DFG
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_DFH)).2 area_DFH
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_DFO)).2 area_DFO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_DGH)).2 area_DGH
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_DGO)).2 area_DGO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_DHO)).2 area_DHO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_EFG)).2 area_EFG
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_EFH)).2 area_EFH
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_EFO)).2 area_EFO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_EGH)).2 area_EGH
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_EGO)).2 area_EGO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_EHO)).2 area_EHO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_FGH)).2 area_FGH
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_FGO)).2 area_FGO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_FHO)).2 area_FHO
  · exact (le_triangleArea_of_pos hA (lt_of_lt_of_le (by linarith [hA]) area_GHO)).2 area_GHO

end Heilbronn.Nine.Construction
