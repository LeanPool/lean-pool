/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.MasterCommon
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.WingAA1Sound
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.Shards.WingQHLMergedD2Tree
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.Shards.WingQHHMergedD2LoTree
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.Shards.WingQHHMergedD2HiTree
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.Shards.M2DM12Trees
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.Shards.M2DQHTree

/-!
# Master M1

Kepler.Nli.OxCompact.Masters.MasterM1 — Master Theorem M1 (`Q` Quarter Regimes: `Q_L` 24 slices +
`Q_H` 114 slices = 138 slices).

Also exports the 4 merged `Q/H` wing-concavity theorems (`d2_QH_L_{lo,hi}`, `d2_QH_H_{lo,hi}`)
reused verbatim by `MasterM2` and `MasterM4` via exact `Q ↔ H` scale invariance!
-/

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters

open OxI Kepler.Nli.Engines.OxCompact Kepler.Nli.Engines.FlatJet56
open Kepler.Nli.OxCompact.Masters.Shards.WingCfg
open Kepler.Nli.OxCompact.Masters.Shards.M2DCfg


private theorem rootB_of_d2 {cfg1 cfg2 : OxDebtCfg} {root : CBox6}
    (hlm : cfg1.lmMask = cfg2.lmMask)
    (h : checkD2WingRootB cfg2 root = true) : checkDerivRootB cfg1 root = true := by
  rw [checkDerivRootB_congr_lmMask hlm, ← checkDerivRootCoreB_eq]
  unfold checkD2WingRootB at h
  exact ((Bool.and_eq_true _ _).mp h).2

theorem d2_QH_L_lo : ∀ x, (tBox rootQHLMergedD2Lo).mem x → 0 < oxD2WingTarget
  cfgQHLMergedD2Lo x :=
  oxD2Wing_pos_of_aa1_tree cfgQHLMergedD2Lo rootQHLMergedD2Lo
    Kepler.Nli.OxCompact.Masters.Shards.WingQHLMergedD2LoTree.tree
    Kepler.Nli.OxCompact.Masters.Shards.WingQHLMergedD2LoTree.htree

theorem d2_QH_L_hi : ∀ x, (tBox rootQHLMergedD2Hi).mem x → 0 < oxD2WingTarget
  cfgQHLMergedD2Hi x :=
  oxD2Wing_pos_of_aa1_tree cfgQHLMergedD2Hi rootQHLMergedD2Hi
    Kepler.Nli.OxCompact.Masters.Shards.WingQHLMergedD2HiTree.tree
    Kepler.Nli.OxCompact.Masters.Shards.WingQHLMergedD2HiTree.htree

theorem d2_QH_H_lo : ∀ x, (tBox rootQHHMergedD2Lo).mem x → 0 < oxD2WingTarget
  cfgQHHMergedD2Lo x :=
  oxD2Wing_pos_of_aa1_tree cfgQHHMergedD2Lo rootQHHMergedD2Lo
    Kepler.Nli.OxCompact.Masters.Shards.WingQHHMergedD2LoTree.tree
    Kepler.Nli.OxCompact.Masters.Shards.WingQHHMergedD2LoTree.htree

theorem d2_QH_H_hi : ∀ x, (tBox rootQHHMergedD2Hi).mem x → 0 < oxD2WingTarget
  cfgQHHMergedD2Hi x :=
  oxD2Wing_pos_of_aa1_tree cfgQHHMergedD2Hi rootQHHMergedD2Hi
    Kepler.Nli.OxCompact.Masters.Shards.WingQHHMergedD2HiTree.tree
    Kepler.Nli.OxCompact.Masters.Shards.WingQHHMergedD2HiTree.htree

private theorem m2d_Q_L_lo : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2QL.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2QL.hi 0) : ℝ) →
    (qrToQ (root2QL.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2QL.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pLoQL k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨false, true, true, cdLoQL, w.1, w.2.1, w.2.2.1, w.2.2.2, pLoQL k⟩)
        (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgLoQL0 root2QL Shards.M2DQLTree.batchesLo0
      Shards.M2DQLTree.treeLo0 Shards.M2DQLTree.hroot_lo_0 Shards.M2DQLTree.hbatches_lo_0
      Shards.M2DQLTree.htree_lo_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_L_1 root2QL Shards.M2DQLTree.batches_lo_1
      Shards.M2DQLTree.tree_lo_1 Shards.M2DQLTree.hroot_lo_1 Shards.M2DQLTree.hbatches_lo_1
      Shards.M2DQLTree.htree_lo_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_L_2 root2QL Shards.M2DQLTree.batches_lo_2
      Shards.M2DQLTree.tree_lo_2 Shards.M2DQLTree.hroot_lo_2 Shards.M2DQLTree.hbatches_lo_2
      Shards.M2DQLTree.htree_lo_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoQL3 root2QL Shards.M2DQLTree.batchesLo3
      Shards.M2DQLTree.treeLo3 Shards.M2DQLTree.hroot_lo_3 Shards.M2DQLTree.hbatches_lo_3
      Shards.M2DQLTree.htree_lo_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoQL4 root2QL Shards.M2DQLTree.batchesLo4
      Shards.M2DQLTree.treeLo4 Shards.M2DQLTree.hroot_lo_4 Shards.M2DQLTree.hbatches_lo_4
      Shards.M2DQLTree.htree_lo_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoQL5 root2QL Shards.M2DQLTree.batchesLo5
      Shards.M2DQLTree.treeLo5 Shards.M2DQLTree.hroot_lo_5 Shards.M2DQLTree.hbatches_lo_5
      Shards.M2DQLTree.htree_lo_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoQL6 root2QL Shards.M2DQLTree.batchesLo6
      Shards.M2DQLTree.treeLo6 Shards.M2DQLTree.hroot_lo_6 Shards.M2DQLTree.hbatches_lo_6
      Shards.M2DQLTree.htree_lo_6 y1 y4 h1l h1h h4l h4h

private theorem m2d_Q_L_hi : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2QL.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2QL.hi 0) : ℝ) →
    (qrToQ (root2QL.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2QL.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pHiQL k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨false, true, true, cdHiQL, w.1, w.2.1, w.2.2.1, w.2.2.2, pHiQL k⟩)
        (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgHiQL0 root2QL Shards.M2DQLTree.batchesHi0
      Shards.M2DQLTree.treeHi0 Shards.M2DQLTree.hroot_hi_0 Shards.M2DQLTree.hbatches_hi_0
      Shards.M2DQLTree.htree_hi_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_L_1 root2QL Shards.M2DQLTree.batches_hi_1
      Shards.M2DQLTree.tree_hi_1 Shards.M2DQLTree.hroot_hi_1 Shards.M2DQLTree.hbatches_hi_1
      Shards.M2DQLTree.htree_hi_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_L_2 root2QL Shards.M2DQLTree.batches_hi_2
      Shards.M2DQLTree.tree_hi_2 Shards.M2DQLTree.hroot_hi_2 Shards.M2DQLTree.hbatches_hi_2
      Shards.M2DQLTree.htree_hi_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiQL3 root2QL Shards.M2DQLTree.batchesHi3
      Shards.M2DQLTree.treeHi3 Shards.M2DQLTree.hroot_hi_3 Shards.M2DQLTree.hbatches_hi_3
      Shards.M2DQLTree.htree_hi_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiQL4 root2QL Shards.M2DQLTree.batchesHi4
      Shards.M2DQLTree.treeHi4 Shards.M2DQLTree.hroot_hi_4 Shards.M2DQLTree.hbatches_hi_4
      Shards.M2DQLTree.htree_hi_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiQL5 root2QL Shards.M2DQLTree.batchesHi5
      Shards.M2DQLTree.treeHi5 Shards.M2DQLTree.hroot_hi_5 Shards.M2DQLTree.hbatches_hi_5
      Shards.M2DQLTree.htree_hi_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiQL6 root2QL Shards.M2DQLTree.batchesHi6
      Shards.M2DQLTree.treeHi6 Shards.M2DQLTree.hroot_hi_6 Shards.M2DQLTree.hbatches_hi_6
      Shards.M2DQLTree.htree_hi_6 y1 y4 h1l h1h h4l h4h

private theorem m2d_Q_H_lo : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2QH.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2QH.hi 0) : ℝ) →
    (qrToQ (root2QH.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2QH.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pLoQH k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨false, false, true, cdLoQH, w.1, w.2.1, w.2.2.1, w.2.2.2, pLoQH
        k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgLoQH0 root2QH Shards.M2DQHTree.batchesLo0
      Shards.M2DQHTree.treeLo0 Shards.M2DQHTree.hroot_lo_0 Shards.M2DQHTree.hbatches_lo_0
      Shards.M2DQHTree.htree_lo_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_H_1 root2QH Shards.M2DQHTree.batches_lo_1
      Shards.M2DQHTree.tree_lo_1 Shards.M2DQHTree.hroot_lo_1 Shards.M2DQHTree.hbatches_lo_1
      Shards.M2DQHTree.htree_lo_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_H_2 root2QH Shards.M2DQHTree.batches_lo_2
      Shards.M2DQHTree.tree_lo_2 Shards.M2DQHTree.hroot_lo_2 Shards.M2DQHTree.hbatches_lo_2
      Shards.M2DQHTree.htree_lo_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoQH3 root2QH Shards.M2DQHTree.batchesLo3
      Shards.M2DQHTree.treeLo3 Shards.M2DQHTree.hroot_lo_3 Shards.M2DQHTree.hbatches_lo_3
      Shards.M2DQHTree.htree_lo_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoQH4 root2QH Shards.M2DQHTree.batchesLo4
      Shards.M2DQHTree.treeLo4 Shards.M2DQHTree.hroot_lo_4 Shards.M2DQHTree.hbatches_lo_4
      Shards.M2DQHTree.htree_lo_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoQH5 root2QH Shards.M2DQHTree.batchesLo5
      Shards.M2DQHTree.treeLo5 Shards.M2DQHTree.hroot_lo_5 Shards.M2DQHTree.hbatches_lo_5
      Shards.M2DQHTree.htree_lo_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoQH6 root2QH Shards.M2DQHTree.batchesLo6
      Shards.M2DQHTree.treeLo6 Shards.M2DQHTree.hroot_lo_6 Shards.M2DQHTree.hbatches_lo_6
      Shards.M2DQHTree.htree_lo_6 y1 y4 h1l h1h h4l h4h

private theorem m2d_Q_H_hi : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2QH.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2QH.hi 0) : ℝ) →
    (qrToQ (root2QH.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2QH.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pHiQH k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨false, false, true, cdHiQH, w.1, w.2.1, w.2.2.1, w.2.2.2, pHiQH
        k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgHiQH0 root2QH Shards.M2DQHTree.batchesHi0
      Shards.M2DQHTree.treeHi0 Shards.M2DQHTree.hroot_hi_0 Shards.M2DQHTree.hbatches_hi_0
      Shards.M2DQHTree.htree_hi_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_H_1 root2QH Shards.M2DQHTree.batches_hi_1
      Shards.M2DQHTree.tree_hi_1 Shards.M2DQHTree.hroot_hi_1 Shards.M2DQHTree.hbatches_hi_1
      Shards.M2DQHTree.htree_hi_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_H_2 root2QH Shards.M2DQHTree.batches_hi_2
      Shards.M2DQHTree.tree_hi_2 Shards.M2DQHTree.hroot_hi_2 Shards.M2DQHTree.hbatches_hi_2
      Shards.M2DQHTree.htree_hi_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiQH3 root2QH Shards.M2DQHTree.batchesHi3
      Shards.M2DQHTree.treeHi3 Shards.M2DQHTree.hroot_hi_3 Shards.M2DQHTree.hbatches_hi_3
      Shards.M2DQHTree.htree_hi_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiQH4 root2QH Shards.M2DQHTree.batchesHi4
      Shards.M2DQHTree.treeHi4 Shards.M2DQHTree.hroot_hi_4 Shards.M2DQHTree.hbatches_hi_4
      Shards.M2DQHTree.htree_hi_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiQH5 root2QH Shards.M2DQHTree.batchesHi5
      Shards.M2DQHTree.treeHi5 Shards.M2DQHTree.hroot_hi_5 Shards.M2DQHTree.hbatches_hi_5
      Shards.M2DQHTree.htree_hi_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiQH6 root2QH Shards.M2DQHTree.batchesHi6
      Shards.M2DQHTree.treeHi6 Shards.M2DQHTree.hroot_hi_6 Shards.M2DQHTree.hbatches_hi_6
      Shards.M2DQHTree.htree_hi_6 y1 y4 h1l h1h h4l h4h

/-- **Master Theorem M1a (`Q_L`)**: covers all 24 quarter slices with `y1 ∈ [2.4635, 2.52]`. -/
theorem master_Q_L {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLoQL cdHiQL pLoQL pHiQL false cB cA cBb cC a1 b1 a4 b4 =
      true)
    (hsub1 : (qrToQ (root2QL.lo 0) : ℝ) ≤ (qrToQ a1 : ℝ) ∧ (qrToQ b1 : ℝ) ≤ (qrToQ (root2QL.hi
      0) : ℝ))
    (hsub4 : (qrToQ (root2QL.lo 1) : ℝ) ≤ (qrToQ a4 : ℝ) ∧ (qrToQ b4 : ℝ) ≤ (qrToQ (root2QL.hi
      1) : ℝ))
    {x : Fin 6 → ℝ}
    (hx0 : (qrToQ a1 : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ b1 : ℝ))
    (hx1 : (qrToQ wLoQR : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ wHiQR : ℝ))
    (hx2 : (qrToQ wLoQR : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ wHiQR : ℝ))
    (hx3 : (qrToQ a4 : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ b4 : ℝ))
    (hx4 : (qrToQ wLoQR : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ wHiQR : ℝ))
    (hx5 : (qrToQ wLoQR : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ wHiQR : ℝ)) :
    0 < oxGenFCfg ⟨false, false, vec6 true true true true true true, cB, cA, cBb, cC⟩ x :=
  master_d2_regime_close false true true rootQHLMergedD2Lo root2QL
    cdLoQL cdHiQL pLoQL pHiQL cfgQHLMergedD2Lo cfgQHLMergedD2Hi
    (rootB_of_d2 rfl Kepler.Nli.OxCompact.Masters.Shards.WingQHLMergedD2LoTree.hrootB)
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    (by dsimp [cfgQHLMergedD2Lo, cdLoQL]; simp only [qrToQ_eq_div]; norm_num)
    (by dsimp [cfgQHLMergedD2Hi, cdHiQL]; simp only [qrToQ_eq_div]; norm_num)
    ⟨rfl, rfl,
      by dsimp [rootQHLMergedD2Lo, root2QL, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num,
      by dsimp [rootQHLMergedD2Lo, root2QL, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num⟩
    d2_QH_L_lo d2_QH_L_hi m2d_Q_L_lo m2d_Q_L_hi
    hbern hsub1 hsub4 hx0 hx1 hx2 hx3 hx4 hx5

/-- **Master Theorem M1b (`Q_H`)**: covers all 114 quarter slices with `y1 ∈ [2.52, 2.6508]`. -/
theorem master_Q_H {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLoQH cdHiQH pLoQH pHiQH false cB cA cBb cC a1 b1 a4 b4 =
      true)
    (hsub1 : (qrToQ (root2QH.lo 0) : ℝ) ≤ (qrToQ a1 : ℝ) ∧ (qrToQ b1 : ℝ) ≤ (qrToQ (root2QH.hi
      0) : ℝ))
    (hsub4 : (qrToQ (root2QH.lo 1) : ℝ) ≤ (qrToQ a4 : ℝ) ∧ (qrToQ b4 : ℝ) ≤ (qrToQ (root2QH.hi
      1) : ℝ))
    {x : Fin 6 → ℝ}
    (hx0 : (qrToQ a1 : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ b1 : ℝ))
    (hx1 : (qrToQ wLoQR : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ wHiQR : ℝ))
    (hx2 : (qrToQ wLoQR : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ wHiQR : ℝ))
    (hx3 : (qrToQ a4 : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ b4 : ℝ))
    (hx4 : (qrToQ wLoQR : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ wHiQR : ℝ))
    (hx5 : (qrToQ wLoQR : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ wHiQR : ℝ)) :
    0 < oxGenFCfg ⟨false, false, vec6 false true true true true true, cB, cA, cBb, cC⟩ x :=
  master_d2_regime_close false false true rootQHHMergedD2Lo root2QH
    cdLoQH cdHiQH pLoQH pHiQH cfgQHHMergedD2Lo cfgQHHMergedD2Hi
    (rootB_of_d2 rfl Kepler.Nli.OxCompact.Masters.Shards.WingQHHMergedD2LoTree.hrootB)
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    (by dsimp [cfgQHHMergedD2Lo, cdLoQH]; simp only [qrToQ_eq_div]; norm_num)
    (by dsimp [cfgQHHMergedD2Hi, cdHiQH]; simp only [qrToQ_eq_div]; norm_num)
    ⟨rfl, rfl,
      by dsimp [rootQHHMergedD2Lo, root2QH, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num,
      by dsimp [rootQHHMergedD2Lo, root2QH, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num⟩
    d2_QH_H_lo d2_QH_H_hi m2d_Q_H_lo m2d_Q_H_hi
    hbern hsub1 hsub4 hx0 hx1 hx2 hx3 hx4 hx5

end Kepler.Nli.OxCompact.Masters
