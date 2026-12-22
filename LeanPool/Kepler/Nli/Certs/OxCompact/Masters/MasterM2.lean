/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.MasterM1
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.Shards.M2DM12Trees

/-!
# Master M2

Kepler.Nli.OxCompact.Masters.MasterM2 — Master Theorem M2 (`H_y4 ≤ 2·h0`: `H_LL` 4 slices + `H_HL`
13 slices = 17 slices).

Reuses the 4 merged `Q` wing-concavity theorems from `MasterM1` with **0** extra wing certs
via exact scale invariance `oxD2WingTarget_scale_half`!
-/

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters

open OxI Kepler.Nli.Engines.OxCompact
open Kepler.Nli.OxCompact.Masters.Shards.WingCfg
open Kepler.Nli.OxCompact.Masters.Shards.M2DCfg


private theorem rootB_of_d2 {cfg1 cfg2 : OxDebtCfg} {root : CBox6}
    (hlm : cfg1.lmMask = cfg2.lmMask)
    (h : checkD2WingRootB cfg2 root = true) : checkDerivRootB cfg1 root = true := by
  rw [checkDerivRootB_congr_lmMask hlm, ← checkDerivRootCoreB_eq]
  unfold checkD2WingRootB at h
  exact ((Bool.and_eq_true _ _).mp h).2

/-- Rational parameters for checking an Ox3q1h debt inequality for upstream entry
`cfgH_LL_d2_lo`. -/
noncomputable def cfgH_LL_d2_lo : OxDebtCfg :=
  ⟨true, false, vec6 true true true true true true, ⟨(-23 : Int), 199⟩, dZero, dZero, dZero⟩
/-- Rational parameters for checking an Ox3q1h debt inequality for upstream entry
`cfgH_LL_d2_hi`. -/
noncomputable def cfgH_LL_d2_hi : OxDebtCfg :=
  ⟨true, false, vec6 true true true true true true, ⟨(163 : Int), 2499⟩, dZero, dZero, dZero⟩
/-- Rational parameters for checking an Ox3q1h debt inequality for upstream entry
`cfgH_HL_d2_lo`. -/
noncomputable def cfgH_HL_d2_lo : OxDebtCfg :=
  ⟨true, false, vec6 false true true true true true, ⟨(-443 : Int), 2499⟩, dZero, dZero, dZero⟩
/-- Rational parameters for checking an Ox3q1h debt inequality for upstream entry
`cfgH_HL_d2_hi`. -/
noncomputable def cfgH_HL_d2_hi : OxDebtCfg :=
  ⟨true, false, vec6 false true true true true true, ⟨(163 : Int), 2499⟩, dZero, dZero, dZero⟩

theorem d2_H_LL_lo : ∀ x, (tBox root_QH_L_merged_d2_lo).mem x → 0 < oxD2WingTarget cfgH_LL_d2_lo x
  := by
  intro x hx
  rw [oxD2WingTarget_scale_half (cfgQ := cfg_QH_L_merged_d2_lo) (cfgH := cfgH_LL_d2_lo) rfl rfl rfl
    (by dsimp [cfg_QH_L_merged_d2_lo, cfgH_LL_d2_lo]; simp only [qrVal_eq_div]; norm_num)]
  linarith [d2_QH_L_lo x hx]

theorem d2_H_LL_hi : ∀ x, (tBox root_QH_L_merged_d2_lo).mem x → 0 < oxD2WingTarget cfgH_LL_d2_hi x
  := by
  intro x hx
  rw [oxD2WingTarget_scale_half (cfgQ := cfg_QH_L_merged_d2_hi) (cfgH := cfgH_LL_d2_hi) rfl rfl rfl
    (by dsimp [cfg_QH_L_merged_d2_hi, cfgH_LL_d2_hi]; simp only [qrVal_eq_div]; norm_num)]
  linarith [d2_QH_L_hi x hx]

theorem d2_H_HL_lo : ∀ x, (tBox root_QH_H_merged_d2_lo).mem x → 0 < oxD2WingTarget cfgH_HL_d2_lo x
  := by
  intro x hx
  rw [oxD2WingTarget_scale_half (cfgQ := cfg_QH_H_merged_d2_lo) (cfgH := cfgH_HL_d2_lo) rfl rfl rfl
    (by dsimp [cfg_QH_H_merged_d2_lo, cfgH_HL_d2_lo]; simp only [qrVal_eq_div]; norm_num)]
  linarith [d2_QH_H_lo x hx]

theorem d2_H_HL_hi : ∀ x, (tBox root_QH_H_merged_d2_lo).mem x → 0 < oxD2WingTarget cfgH_HL_d2_hi x
  := by
  intro x hx
  rw [oxD2WingTarget_scale_half (cfgQ := cfg_QH_H_merged_d2_hi) (cfgH := cfgH_HL_d2_hi) rfl rfl rfl
    (by dsimp [cfg_QH_H_merged_d2_hi, cfgH_HL_d2_hi]; simp only [qrVal_eq_div]; norm_num)]
  linarith [d2_QH_H_hi x hx]

private theorem m2d_H_LL_lo : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_H_LL.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_H_LL.hi 0) : ℝ) →
    (qrToQ (root2_H_LL.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_H_LL.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pLo_H_LL k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, true, true, cdLo_H_LL, w.1, w.2.1, w.2.2.1, w.2.2.2, pLo_H_LL
        k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_LL_0 root2_H_LL Shards.M2D_H_LL_Tree.batches_lo_0
      Shards.M2D_H_LL_Tree.tree_lo_0 Shards.M2D_H_LL_Tree.hroot_lo_0
      Shards.M2D_H_LL_Tree.hbatches_lo_0 Shards.M2D_H_LL_Tree.htree_lo_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_LL_1 root2_H_LL Shards.M2D_H_LL_Tree.batches_lo_1
      Shards.M2D_H_LL_Tree.tree_lo_1 Shards.M2D_H_LL_Tree.hroot_lo_1
      Shards.M2D_H_LL_Tree.hbatches_lo_1 Shards.M2D_H_LL_Tree.htree_lo_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_LL_2 root2_H_LL Shards.M2D_H_LL_Tree.batches_lo_2
      Shards.M2D_H_LL_Tree.tree_lo_2 Shards.M2D_H_LL_Tree.hroot_lo_2
      Shards.M2D_H_LL_Tree.hbatches_lo_2 Shards.M2D_H_LL_Tree.htree_lo_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_LL_3 root2_H_LL Shards.M2D_H_LL_Tree.batches_lo_3
      Shards.M2D_H_LL_Tree.tree_lo_3 Shards.M2D_H_LL_Tree.hroot_lo_3
      Shards.M2D_H_LL_Tree.hbatches_lo_3 Shards.M2D_H_LL_Tree.htree_lo_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_LL_4 root2_H_LL Shards.M2D_H_LL_Tree.batches_lo_4
      Shards.M2D_H_LL_Tree.tree_lo_4 Shards.M2D_H_LL_Tree.hroot_lo_4
      Shards.M2D_H_LL_Tree.hbatches_lo_4 Shards.M2D_H_LL_Tree.htree_lo_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_LL_5 root2_H_LL Shards.M2D_H_LL_Tree.batches_lo_5
      Shards.M2D_H_LL_Tree.tree_lo_5 Shards.M2D_H_LL_Tree.hroot_lo_5
      Shards.M2D_H_LL_Tree.hbatches_lo_5 Shards.M2D_H_LL_Tree.htree_lo_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_LL_6 root2_H_LL Shards.M2D_H_LL_Tree.batches_lo_6
      Shards.M2D_H_LL_Tree.tree_lo_6 Shards.M2D_H_LL_Tree.hroot_lo_6
      Shards.M2D_H_LL_Tree.hbatches_lo_6 Shards.M2D_H_LL_Tree.htree_lo_6 y1 y4 h1l h1h h4l h4h

private theorem m2d_H_LL_hi : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_H_LL.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_H_LL.hi 0) : ℝ) →
    (qrToQ (root2_H_LL.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_H_LL.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pHi_H_LL k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, true, true, cdHi_H_LL, w.1, w.2.1, w.2.2.1, w.2.2.2, pHi_H_LL
        k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_LL_0 root2_H_LL Shards.M2D_H_LL_Tree.batches_hi_0
      Shards.M2D_H_LL_Tree.tree_hi_0 Shards.M2D_H_LL_Tree.hroot_hi_0
      Shards.M2D_H_LL_Tree.hbatches_hi_0 Shards.M2D_H_LL_Tree.htree_hi_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_LL_1 root2_H_LL Shards.M2D_H_LL_Tree.batches_hi_1
      Shards.M2D_H_LL_Tree.tree_hi_1 Shards.M2D_H_LL_Tree.hroot_hi_1
      Shards.M2D_H_LL_Tree.hbatches_hi_1 Shards.M2D_H_LL_Tree.htree_hi_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_LL_2 root2_H_LL Shards.M2D_H_LL_Tree.batches_hi_2
      Shards.M2D_H_LL_Tree.tree_hi_2 Shards.M2D_H_LL_Tree.hroot_hi_2
      Shards.M2D_H_LL_Tree.hbatches_hi_2 Shards.M2D_H_LL_Tree.htree_hi_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_LL_3 root2_H_LL Shards.M2D_H_LL_Tree.batches_hi_3
      Shards.M2D_H_LL_Tree.tree_hi_3 Shards.M2D_H_LL_Tree.hroot_hi_3
      Shards.M2D_H_LL_Tree.hbatches_hi_3 Shards.M2D_H_LL_Tree.htree_hi_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_LL_4 root2_H_LL Shards.M2D_H_LL_Tree.batches_hi_4
      Shards.M2D_H_LL_Tree.tree_hi_4 Shards.M2D_H_LL_Tree.hroot_hi_4
      Shards.M2D_H_LL_Tree.hbatches_hi_4 Shards.M2D_H_LL_Tree.htree_hi_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_LL_5 root2_H_LL Shards.M2D_H_LL_Tree.batches_hi_5
      Shards.M2D_H_LL_Tree.tree_hi_5 Shards.M2D_H_LL_Tree.hroot_hi_5
      Shards.M2D_H_LL_Tree.hbatches_hi_5 Shards.M2D_H_LL_Tree.htree_hi_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_LL_6 root2_H_LL Shards.M2D_H_LL_Tree.batches_hi_6
      Shards.M2D_H_LL_Tree.tree_hi_6 Shards.M2D_H_LL_Tree.hroot_hi_6
      Shards.M2D_H_LL_Tree.hbatches_hi_6 Shards.M2D_H_LL_Tree.htree_hi_6 y1 y4 h1l h1h h4l h4h

private theorem m2d_H_HL_lo : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_H_HL.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_H_HL.hi 0) : ℝ) →
    (qrToQ (root2_H_HL.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_H_HL.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pLo_H_HL k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, false, true, cdLo_H_HL, w.1, w.2.1, w.2.2.1, w.2.2.2, pLo_H_HL
        k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_HL_0 root2_H_HL Shards.M2D_H_HL_Tree.batches_lo_0
      Shards.M2D_H_HL_Tree.tree_lo_0 Shards.M2D_H_HL_Tree.hroot_lo_0
      Shards.M2D_H_HL_Tree.hbatches_lo_0 Shards.M2D_H_HL_Tree.htree_lo_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_HL_1 root2_H_HL Shards.M2D_H_HL_Tree.batches_lo_1
      Shards.M2D_H_HL_Tree.tree_lo_1 Shards.M2D_H_HL_Tree.hroot_lo_1
      Shards.M2D_H_HL_Tree.hbatches_lo_1 Shards.M2D_H_HL_Tree.htree_lo_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_HL_2 root2_H_HL Shards.M2D_H_HL_Tree.batches_lo_2
      Shards.M2D_H_HL_Tree.tree_lo_2 Shards.M2D_H_HL_Tree.hroot_lo_2
      Shards.M2D_H_HL_Tree.hbatches_lo_2 Shards.M2D_H_HL_Tree.htree_lo_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_HL_3 root2_H_HL Shards.M2D_H_HL_Tree.batches_lo_3
      Shards.M2D_H_HL_Tree.tree_lo_3 Shards.M2D_H_HL_Tree.hroot_lo_3
      Shards.M2D_H_HL_Tree.hbatches_lo_3 Shards.M2D_H_HL_Tree.htree_lo_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_HL_4 root2_H_HL Shards.M2D_H_HL_Tree.batches_lo_4
      Shards.M2D_H_HL_Tree.tree_lo_4 Shards.M2D_H_HL_Tree.hroot_lo_4
      Shards.M2D_H_HL_Tree.hbatches_lo_4 Shards.M2D_H_HL_Tree.htree_lo_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_HL_5 root2_H_HL Shards.M2D_H_HL_Tree.batches_lo_5
      Shards.M2D_H_HL_Tree.tree_lo_5 Shards.M2D_H_HL_Tree.hroot_lo_5
      Shards.M2D_H_HL_Tree.hbatches_lo_5 Shards.M2D_H_HL_Tree.htree_lo_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_HL_6 root2_H_HL Shards.M2D_H_HL_Tree.batches_lo_6
      Shards.M2D_H_HL_Tree.tree_lo_6 Shards.M2D_H_HL_Tree.hroot_lo_6
      Shards.M2D_H_HL_Tree.hbatches_lo_6 Shards.M2D_H_HL_Tree.htree_lo_6 y1 y4 h1l h1h h4l h4h

private theorem m2d_H_HL_hi : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_H_HL.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_H_HL.hi 0) : ℝ) →
    (qrToQ (root2_H_HL.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_H_HL.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pHi_H_HL k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, false, true, cdHi_H_HL, w.1, w.2.1, w.2.2.1, w.2.2.2, pHi_H_HL
        k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_HL_0 root2_H_HL Shards.M2D_H_HL_Tree.batches_hi_0
      Shards.M2D_H_HL_Tree.tree_hi_0 Shards.M2D_H_HL_Tree.hroot_hi_0
      Shards.M2D_H_HL_Tree.hbatches_hi_0 Shards.M2D_H_HL_Tree.htree_hi_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_HL_1 root2_H_HL Shards.M2D_H_HL_Tree.batches_hi_1
      Shards.M2D_H_HL_Tree.tree_hi_1 Shards.M2D_H_HL_Tree.hroot_hi_1
      Shards.M2D_H_HL_Tree.hbatches_hi_1 Shards.M2D_H_HL_Tree.htree_hi_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_HL_2 root2_H_HL Shards.M2D_H_HL_Tree.batches_hi_2
      Shards.M2D_H_HL_Tree.tree_hi_2 Shards.M2D_H_HL_Tree.hroot_hi_2
      Shards.M2D_H_HL_Tree.hbatches_hi_2 Shards.M2D_H_HL_Tree.htree_hi_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_HL_3 root2_H_HL Shards.M2D_H_HL_Tree.batches_hi_3
      Shards.M2D_H_HL_Tree.tree_hi_3 Shards.M2D_H_HL_Tree.hroot_hi_3
      Shards.M2D_H_HL_Tree.hbatches_hi_3 Shards.M2D_H_HL_Tree.htree_hi_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_HL_4 root2_H_HL Shards.M2D_H_HL_Tree.batches_hi_4
      Shards.M2D_H_HL_Tree.tree_hi_4 Shards.M2D_H_HL_Tree.hroot_hi_4
      Shards.M2D_H_HL_Tree.hbatches_hi_4 Shards.M2D_H_HL_Tree.htree_hi_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_HL_5 root2_H_HL Shards.M2D_H_HL_Tree.batches_hi_5
      Shards.M2D_H_HL_Tree.tree_hi_5 Shards.M2D_H_HL_Tree.hroot_hi_5
      Shards.M2D_H_HL_Tree.hbatches_hi_5 Shards.M2D_H_HL_Tree.htree_hi_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_HL_6 root2_H_HL Shards.M2D_H_HL_Tree.batches_hi_6
      Shards.M2D_H_HL_Tree.tree_hi_6 Shards.M2D_H_HL_Tree.hroot_hi_6
      Shards.M2D_H_HL_Tree.hbatches_hi_6 Shards.M2D_H_HL_Tree.htree_hi_6 y1 y4 h1l h1h h4l h4h

/-- **Master Theorem M2a (`H_LL`)**: covers all 4 half-quarter slices with `y1, y4 ∈ [2.4635,
2.52]`. -/
theorem master_H_LL {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLo_H_LL cdHi_H_LL pLo_H_LL pHi_H_LL true cB cA cBb cC a1 b1 a4 b4
      = true)
    (hsub1 : (qrToQ (root2_H_LL.lo 0) : ℝ) ≤ (qrToQ a1 : ℝ) ∧ (qrToQ b1 : ℝ) ≤ (qrToQ (root2_H_LL.hi
      0) : ℝ))
    (hsub4 : (qrToQ (root2_H_LL.lo 1) : ℝ) ≤ (qrToQ a4 : ℝ) ∧ (qrToQ b4 : ℝ) ≤ (qrToQ (root2_H_LL.hi
      1) : ℝ))
    {x : Fin 6 → ℝ}
    (hx0 : (qrToQ a1 : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ b1 : ℝ))
    (hx1 : (qrToQ wLoQR : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ wHiQR : ℝ))
    (hx2 : (qrToQ wLoQR : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ wHiQR : ℝ))
    (hx3 : (qrToQ a4 : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ b4 : ℝ))
    (hx4 : (qrToQ wLoQR : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ wHiQR : ℝ))
    (hx5 : (qrToQ wLoQR : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ wHiQR : ℝ)) :
    0 < oxGenFCfg ⟨true, true, vec6 true true true true true true, cB, cA, cBb, cC⟩ x :=
  master_d2_regime_close true true true root_QH_L_merged_d2_lo root2_H_LL
    cdLo_H_LL cdHi_H_LL pLo_H_LL pHi_H_LL cfgH_LL_d2_lo cfgH_LL_d2_hi
    (rootB_of_d2 rfl Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_lo_Tree.hrootB)
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    (by dsimp [cfgH_LL_d2_lo, cdLo_H_LL]; simp only [qrToQ_eq_div]; norm_num)
    (by dsimp [cfgH_LL_d2_hi, cdHi_H_LL]; simp only [qrToQ_eq_div]; norm_num)
    ⟨rfl, rfl,
      by dsimp [root_QH_L_merged_d2_lo, root2_H_LL, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num,
      by dsimp [root_QH_L_merged_d2_lo, root2_H_LL, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num⟩
    d2_H_LL_lo d2_H_LL_hi m2d_H_LL_lo m2d_H_LL_hi
    hbern hsub1 hsub4 hx0 hx1 hx2 hx3 hx4 hx5

/-- **Master Theorem M2b (`H_HL`)**: covers all 13 half-quarter slices with `y1 ∈ [2.52, 2.6508], y4
∈ [2.4635, 2.52]`. -/
theorem master_H_HL {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLo_H_HL cdHi_H_HL pLo_H_HL pHi_H_HL true cB cA cBb cC a1 b1 a4 b4
      = true)
    (hsub1 : (qrToQ (root2_H_HL.lo 0) : ℝ) ≤ (qrToQ a1 : ℝ) ∧ (qrToQ b1 : ℝ) ≤ (qrToQ (root2_H_HL.hi
      0) : ℝ))
    (hsub4 : (qrToQ (root2_H_HL.lo 1) : ℝ) ≤ (qrToQ a4 : ℝ) ∧ (qrToQ b4 : ℝ) ≤ (qrToQ (root2_H_HL.hi
      1) : ℝ))
    {x : Fin 6 → ℝ}
    (hx0 : (qrToQ a1 : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ b1 : ℝ))
    (hx1 : (qrToQ wLoQR : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ wHiQR : ℝ))
    (hx2 : (qrToQ wLoQR : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ wHiQR : ℝ))
    (hx3 : (qrToQ a4 : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ b4 : ℝ))
    (hx4 : (qrToQ wLoQR : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ wHiQR : ℝ))
    (hx5 : (qrToQ wLoQR : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ wHiQR : ℝ)) :
    0 < oxGenFCfg ⟨true, true, vec6 false true true true true true, cB, cA, cBb, cC⟩ x :=
  master_d2_regime_close true false true root_QH_H_merged_d2_lo root2_H_HL
    cdLo_H_HL cdHi_H_HL pLo_H_HL pHi_H_HL cfgH_HL_d2_lo cfgH_HL_d2_hi
    (rootB_of_d2 rfl Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_Tree.hrootB)
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    (by dsimp [cfgH_HL_d2_lo, cdLo_H_HL]; simp only [qrToQ_eq_div]; norm_num)
    (by dsimp [cfgH_HL_d2_hi, cdHi_H_HL]; simp only [qrToQ_eq_div]; norm_num)
    ⟨rfl, rfl,
      by dsimp [root_QH_H_merged_d2_lo, root2_H_HL, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num,
      by dsimp [root_QH_H_merged_d2_lo, root2_H_HL, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num⟩
    d2_H_HL_lo d2_H_HL_hi m2d_H_HL_lo m2d_H_HL_hi
    hbern hsub1 hsub4 hx0 hx1 hx2 hx3 hx4 hx5

end Kepler.Nli.OxCompact.Masters
