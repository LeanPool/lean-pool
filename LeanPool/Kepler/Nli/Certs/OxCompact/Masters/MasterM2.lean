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
noncomputable def cfgHLLD2Lo : OxDebtCfg :=
  ⟨true, false, vec6 true true true true true true, ⟨(-23 : Int), 199⟩, dZero, dZero, dZero⟩
/-- Rational parameters for checking an Ox3q1h debt inequality for upstream entry
`cfgH_LL_d2_hi`. -/
noncomputable def cfgHLLD2Hi : OxDebtCfg :=
  ⟨true, false, vec6 true true true true true true, ⟨(163 : Int), 2499⟩, dZero, dZero, dZero⟩
/-- Rational parameters for checking an Ox3q1h debt inequality for upstream entry
`cfgH_HL_d2_lo`. -/
noncomputable def cfgHHLD2Lo : OxDebtCfg :=
  ⟨true, false, vec6 false true true true true true, ⟨(-443 : Int), 2499⟩, dZero, dZero, dZero⟩
/-- Rational parameters for checking an Ox3q1h debt inequality for upstream entry
`cfgH_HL_d2_hi`. -/
noncomputable def cfgHHLD2Hi : OxDebtCfg :=
  ⟨true, false, vec6 false true true true true true, ⟨(163 : Int), 2499⟩, dZero, dZero, dZero⟩

theorem d2_H_LL_lo : ∀ x, (tBox rootQHLMergedD2Lo).mem x → 0 < oxD2WingTarget cfgHLLD2Lo x
  := by
  intro x hx
  rw [oxD2WingTarget_scale_half (cfgQ := cfgQHLMergedD2Lo) (cfgH := cfgHLLD2Lo) rfl rfl rfl
    (by dsimp [cfgQHLMergedD2Lo, cfgHLLD2Lo]; simp only [qrVal_eq_div]; norm_num)]
  linarith [d2_QH_L_lo x hx]

theorem d2_H_LL_hi : ∀ x, (tBox rootQHLMergedD2Lo).mem x → 0 < oxD2WingTarget cfgHLLD2Hi x
  := by
  intro x hx
  rw [oxD2WingTarget_scale_half (cfgQ := cfgQHLMergedD2Hi) (cfgH := cfgHLLD2Hi) rfl rfl rfl
    (by dsimp [cfgQHLMergedD2Hi, cfgHLLD2Hi]; simp only [qrVal_eq_div]; norm_num)]
  linarith [d2_QH_L_hi x hx]

theorem d2_H_HL_lo : ∀ x, (tBox rootQHHMergedD2Lo).mem x → 0 < oxD2WingTarget cfgHHLD2Lo x
  := by
  intro x hx
  rw [oxD2WingTarget_scale_half (cfgQ := cfgQHHMergedD2Lo) (cfgH := cfgHHLD2Lo) rfl rfl rfl
    (by dsimp [cfgQHHMergedD2Lo, cfgHHLD2Lo]; simp only [qrVal_eq_div]; norm_num)]
  linarith [d2_QH_H_lo x hx]

theorem d2_H_HL_hi : ∀ x, (tBox rootQHHMergedD2Lo).mem x → 0 < oxD2WingTarget cfgHHLD2Hi x
  := by
  intro x hx
  rw [oxD2WingTarget_scale_half (cfgQ := cfgQHHMergedD2Hi) (cfgH := cfgHHLD2Hi) rfl rfl rfl
    (by dsimp [cfgQHHMergedD2Hi, cfgHHLD2Hi]; simp only [qrVal_eq_div]; norm_num)]
  linarith [d2_QH_H_hi x hx]

private theorem m2d_H_LL_lo : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2HLL.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2HLL.hi 0) : ℝ) →
    (qrToQ (root2HLL.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2HLL.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pLoHLL k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, true, true, cdLoHLL, w.1, w.2.1, w.2.2.1, w.2.2.2, pLoHLL
        k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgLoHLL0 root2HLL Shards.M2DHLLTree.batchesLo0
      Shards.M2DHLLTree.treeLo0 Shards.M2DHLLTree.hroot_lo_0
      Shards.M2DHLLTree.hbatches_lo_0 Shards.M2DHLLTree.htree_lo_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_LL_1 root2HLL Shards.M2DHLLTree.batches_lo_1
      Shards.M2DHLLTree.tree_lo_1 Shards.M2DHLLTree.hroot_lo_1
      Shards.M2DHLLTree.hbatches_lo_1 Shards.M2DHLLTree.htree_lo_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_LL_2 root2HLL Shards.M2DHLLTree.batches_lo_2
      Shards.M2DHLLTree.tree_lo_2 Shards.M2DHLLTree.hroot_lo_2
      Shards.M2DHLLTree.hbatches_lo_2 Shards.M2DHLLTree.htree_lo_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoHLL3 root2HLL Shards.M2DHLLTree.batchesLo3
      Shards.M2DHLLTree.treeLo3 Shards.M2DHLLTree.hroot_lo_3
      Shards.M2DHLLTree.hbatches_lo_3 Shards.M2DHLLTree.htree_lo_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoHLL4 root2HLL Shards.M2DHLLTree.batchesLo4
      Shards.M2DHLLTree.treeLo4 Shards.M2DHLLTree.hroot_lo_4
      Shards.M2DHLLTree.hbatches_lo_4 Shards.M2DHLLTree.htree_lo_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoHLL5 root2HLL Shards.M2DHLLTree.batchesLo5
      Shards.M2DHLLTree.treeLo5 Shards.M2DHLLTree.hroot_lo_5
      Shards.M2DHLLTree.hbatches_lo_5 Shards.M2DHLLTree.htree_lo_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoHLL6 root2HLL Shards.M2DHLLTree.batchesLo6
      Shards.M2DHLLTree.treeLo6 Shards.M2DHLLTree.hroot_lo_6
      Shards.M2DHLLTree.hbatches_lo_6 Shards.M2DHLLTree.htree_lo_6 y1 y4 h1l h1h h4l h4h

private theorem m2d_H_LL_hi : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2HLL.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2HLL.hi 0) : ℝ) →
    (qrToQ (root2HLL.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2HLL.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pHiHLL k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, true, true, cdHiHLL, w.1, w.2.1, w.2.2.1, w.2.2.2, pHiHLL
        k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgHiHLL0 root2HLL Shards.M2DHLLTree.batchesHi0
      Shards.M2DHLLTree.treeHi0 Shards.M2DHLLTree.hroot_hi_0
      Shards.M2DHLLTree.hbatches_hi_0 Shards.M2DHLLTree.htree_hi_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_LL_1 root2HLL Shards.M2DHLLTree.batches_hi_1
      Shards.M2DHLLTree.tree_hi_1 Shards.M2DHLLTree.hroot_hi_1
      Shards.M2DHLLTree.hbatches_hi_1 Shards.M2DHLLTree.htree_hi_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_LL_2 root2HLL Shards.M2DHLLTree.batches_hi_2
      Shards.M2DHLLTree.tree_hi_2 Shards.M2DHLLTree.hroot_hi_2
      Shards.M2DHLLTree.hbatches_hi_2 Shards.M2DHLLTree.htree_hi_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiHLL3 root2HLL Shards.M2DHLLTree.batchesHi3
      Shards.M2DHLLTree.treeHi3 Shards.M2DHLLTree.hroot_hi_3
      Shards.M2DHLLTree.hbatches_hi_3 Shards.M2DHLLTree.htree_hi_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiHLL4 root2HLL Shards.M2DHLLTree.batchesHi4
      Shards.M2DHLLTree.treeHi4 Shards.M2DHLLTree.hroot_hi_4
      Shards.M2DHLLTree.hbatches_hi_4 Shards.M2DHLLTree.htree_hi_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiHLL5 root2HLL Shards.M2DHLLTree.batchesHi5
      Shards.M2DHLLTree.treeHi5 Shards.M2DHLLTree.hroot_hi_5
      Shards.M2DHLLTree.hbatches_hi_5 Shards.M2DHLLTree.htree_hi_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiHLL6 root2HLL Shards.M2DHLLTree.batchesHi6
      Shards.M2DHLLTree.treeHi6 Shards.M2DHLLTree.hroot_hi_6
      Shards.M2DHLLTree.hbatches_hi_6 Shards.M2DHLLTree.htree_hi_6 y1 y4 h1l h1h h4l h4h

private theorem m2d_H_HL_lo : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2HHL.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2HHL.hi 0) : ℝ) →
    (qrToQ (root2HHL.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2HHL.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pLoHHL k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, false, true, cdLoHHL, w.1, w.2.1, w.2.2.1, w.2.2.2, pLoHHL
        k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgLoHHL0 root2HHL Shards.M2DHHLTree.batchesLo0
      Shards.M2DHHLTree.treeLo0 Shards.M2DHHLTree.hroot_lo_0
      Shards.M2DHHLTree.hbatches_lo_0 Shards.M2DHHLTree.htree_lo_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_HL_1 root2HHL Shards.M2DHHLTree.batches_lo_1
      Shards.M2DHHLTree.tree_lo_1 Shards.M2DHHLTree.hroot_lo_1
      Shards.M2DHHLTree.hbatches_lo_1 Shards.M2DHHLTree.htree_lo_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_HL_2 root2HHL Shards.M2DHHLTree.batches_lo_2
      Shards.M2DHHLTree.tree_lo_2 Shards.M2DHHLTree.hroot_lo_2
      Shards.M2DHHLTree.hbatches_lo_2 Shards.M2DHHLTree.htree_lo_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoHHL3 root2HHL Shards.M2DHHLTree.batchesLo3
      Shards.M2DHHLTree.treeLo3 Shards.M2DHHLTree.hroot_lo_3
      Shards.M2DHHLTree.hbatches_lo_3 Shards.M2DHHLTree.htree_lo_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoHHL4 root2HHL Shards.M2DHHLTree.batchesLo4
      Shards.M2DHHLTree.treeLo4 Shards.M2DHHLTree.hroot_lo_4
      Shards.M2DHHLTree.hbatches_lo_4 Shards.M2DHHLTree.htree_lo_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoHHL5 root2HHL Shards.M2DHHLTree.batchesLo5
      Shards.M2DHHLTree.treeLo5 Shards.M2DHHLTree.hroot_lo_5
      Shards.M2DHHLTree.hbatches_lo_5 Shards.M2DHHLTree.htree_lo_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoHHL6 root2HHL Shards.M2DHHLTree.batchesLo6
      Shards.M2DHHLTree.treeLo6 Shards.M2DHHLTree.hroot_lo_6
      Shards.M2DHHLTree.hbatches_lo_6 Shards.M2DHHLTree.htree_lo_6 y1 y4 h1l h1h h4l h4h

private theorem m2d_H_HL_hi : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2HHL.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2HHL.hi 0) : ℝ) →
    (qrToQ (root2HHL.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2HHL.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pHiHHL k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, false, true, cdHiHHL, w.1, w.2.1, w.2.2.1, w.2.2.2, pHiHHL
        k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgHiHHL0 root2HHL Shards.M2DHHLTree.batchesHi0
      Shards.M2DHHLTree.treeHi0 Shards.M2DHHLTree.hroot_hi_0
      Shards.M2DHHLTree.hbatches_hi_0 Shards.M2DHHLTree.htree_hi_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_HL_1 root2HHL Shards.M2DHHLTree.batches_hi_1
      Shards.M2DHHLTree.tree_hi_1 Shards.M2DHHLTree.hroot_hi_1
      Shards.M2DHHLTree.hbatches_hi_1 Shards.M2DHHLTree.htree_hi_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_HL_2 root2HHL Shards.M2DHHLTree.batches_hi_2
      Shards.M2DHHLTree.tree_hi_2 Shards.M2DHHLTree.hroot_hi_2
      Shards.M2DHHLTree.hbatches_hi_2 Shards.M2DHHLTree.htree_hi_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiHHL3 root2HHL Shards.M2DHHLTree.batchesHi3
      Shards.M2DHHLTree.treeHi3 Shards.M2DHHLTree.hroot_hi_3
      Shards.M2DHHLTree.hbatches_hi_3 Shards.M2DHHLTree.htree_hi_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiHHL4 root2HHL Shards.M2DHHLTree.batchesHi4
      Shards.M2DHHLTree.treeHi4 Shards.M2DHHLTree.hroot_hi_4
      Shards.M2DHHLTree.hbatches_hi_4 Shards.M2DHHLTree.htree_hi_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiHHL5 root2HHL Shards.M2DHHLTree.batchesHi5
      Shards.M2DHHLTree.treeHi5 Shards.M2DHHLTree.hroot_hi_5
      Shards.M2DHHLTree.hbatches_hi_5 Shards.M2DHHLTree.htree_hi_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiHHL6 root2HHL Shards.M2DHHLTree.batchesHi6
      Shards.M2DHHLTree.treeHi6 Shards.M2DHHLTree.hroot_hi_6
      Shards.M2DHHLTree.hbatches_hi_6 Shards.M2DHHLTree.htree_hi_6 y1 y4 h1l h1h h4l h4h

/-- **Master Theorem M2a (`H_LL`)**: covers all 4 half-quarter slices with `y1, y4 ∈ [2.4635,
2.52]`. -/
theorem master_H_LL {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLoHLL cdHiHLL pLoHLL pHiHLL true cB cA cBb cC a1 b1 a4 b4
      = true)
    (hsub1 : (qrToQ (root2HLL.lo 0) : ℝ) ≤ (qrToQ a1 : ℝ) ∧ (qrToQ b1 : ℝ) ≤ (qrToQ (root2HLL.hi
      0) : ℝ))
    (hsub4 : (qrToQ (root2HLL.lo 1) : ℝ) ≤ (qrToQ a4 : ℝ) ∧ (qrToQ b4 : ℝ) ≤ (qrToQ (root2HLL.hi
      1) : ℝ))
    {x : Fin 6 → ℝ}
    (hx0 : (qrToQ a1 : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ b1 : ℝ))
    (hx1 : (qrToQ wLoQR : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ wHiQR : ℝ))
    (hx2 : (qrToQ wLoQR : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ wHiQR : ℝ))
    (hx3 : (qrToQ a4 : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ b4 : ℝ))
    (hx4 : (qrToQ wLoQR : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ wHiQR : ℝ))
    (hx5 : (qrToQ wLoQR : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ wHiQR : ℝ)) :
    0 < oxGenFCfg ⟨true, true, vec6 true true true true true true, cB, cA, cBb, cC⟩ x :=
  master_d2_regime_close true true true rootQHLMergedD2Lo root2HLL
    cdLoHLL cdHiHLL pLoHLL pHiHLL cfgHLLD2Lo cfgHLLD2Hi
    (rootB_of_d2 rfl Kepler.Nli.OxCompact.Masters.Shards.WingQHLMergedD2LoTree.hrootB)
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    (by dsimp [cfgHLLD2Lo, cdLoHLL]; simp only [qrToQ_eq_div]; norm_num)
    (by dsimp [cfgHLLD2Hi, cdHiHLL]; simp only [qrToQ_eq_div]; norm_num)
    ⟨rfl, rfl,
      by dsimp [rootQHLMergedD2Lo, root2HLL, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num,
      by dsimp [rootQHLMergedD2Lo, root2HLL, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num⟩
    d2_H_LL_lo d2_H_LL_hi m2d_H_LL_lo m2d_H_LL_hi
    hbern hsub1 hsub4 hx0 hx1 hx2 hx3 hx4 hx5

/-- **Master Theorem M2b (`H_HL`)**: covers all 13 half-quarter slices with `y1 ∈ [2.52, 2.6508], y4
∈ [2.4635, 2.52]`. -/
theorem master_H_HL {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLoHHL cdHiHHL pLoHHL pHiHHL true cB cA cBb cC a1 b1 a4 b4
      = true)
    (hsub1 : (qrToQ (root2HHL.lo 0) : ℝ) ≤ (qrToQ a1 : ℝ) ∧ (qrToQ b1 : ℝ) ≤ (qrToQ (root2HHL.hi
      0) : ℝ))
    (hsub4 : (qrToQ (root2HHL.lo 1) : ℝ) ≤ (qrToQ a4 : ℝ) ∧ (qrToQ b4 : ℝ) ≤ (qrToQ (root2HHL.hi
      1) : ℝ))
    {x : Fin 6 → ℝ}
    (hx0 : (qrToQ a1 : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ b1 : ℝ))
    (hx1 : (qrToQ wLoQR : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ wHiQR : ℝ))
    (hx2 : (qrToQ wLoQR : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ wHiQR : ℝ))
    (hx3 : (qrToQ a4 : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ b4 : ℝ))
    (hx4 : (qrToQ wLoQR : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ wHiQR : ℝ))
    (hx5 : (qrToQ wLoQR : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ wHiQR : ℝ)) :
    0 < oxGenFCfg ⟨true, true, vec6 false true true true true true, cB, cA, cBb, cC⟩ x :=
  master_d2_regime_close true false true rootQHHMergedD2Lo root2HHL
    cdLoHHL cdHiHHL pLoHHL pHiHHL cfgHHLD2Lo cfgHHLD2Hi
    (rootB_of_d2 rfl Kepler.Nli.OxCompact.Masters.Shards.WingQHHMergedD2LoTree.hrootB)
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    (by dsimp [cfgHHLD2Lo, cdLoHHL]; simp only [qrToQ_eq_div]; norm_num)
    (by dsimp [cfgHHLD2Hi, cdHiHHL]; simp only [qrToQ_eq_div]; norm_num)
    ⟨rfl, rfl,
      by dsimp [rootQHHMergedD2Lo, root2HHL, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num,
      by dsimp [rootQHHMergedD2Lo, root2HHL, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num⟩
    d2_H_HL_lo d2_H_HL_hi m2d_H_HL_lo m2d_H_HL_hi
    hbern hsub1 hsub4 hx0 hx1 hx2 hx3 hx4 hx5

end Kepler.Nli.OxCompact.Masters
