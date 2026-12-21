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

theorem d2_QH_L_lo : ∀ x, (tBox root_QH_L_merged_d2_lo).mem x → 0 < oxD2WingTarget
  cfg_QH_L_merged_d2_lo x :=
  oxD2Wing_pos_of_aa1_tree cfg_QH_L_merged_d2_lo root_QH_L_merged_d2_lo
    Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_lo_Tree.tree
    Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_lo_Tree.htree

theorem d2_QH_L_hi : ∀ x, (tBox root_QH_L_merged_d2_hi).mem x → 0 < oxD2WingTarget
  cfg_QH_L_merged_d2_hi x :=
  oxD2Wing_pos_of_aa1_tree cfg_QH_L_merged_d2_hi root_QH_L_merged_d2_hi
    Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_hi_Tree.tree
    Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_hi_Tree.htree

theorem d2_QH_H_lo : ∀ x, (tBox root_QH_H_merged_d2_lo).mem x → 0 < oxD2WingTarget
  cfg_QH_H_merged_d2_lo x :=
  oxD2Wing_pos_of_aa1_tree cfg_QH_H_merged_d2_lo root_QH_H_merged_d2_lo
    Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_Tree.tree
    Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_Tree.htree

theorem d2_QH_H_hi : ∀ x, (tBox root_QH_H_merged_d2_hi).mem x → 0 < oxD2WingTarget
  cfg_QH_H_merged_d2_hi x :=
  oxD2Wing_pos_of_aa1_tree cfg_QH_H_merged_d2_hi root_QH_H_merged_d2_hi
    Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_Tree.tree
    Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_hi_Tree.htree

private theorem m2d_Q_L_lo : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_Q_L.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_Q_L.hi 0) : ℝ) →
    (qrToQ (root2_Q_L.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_Q_L.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pLo_Q_L k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨false, true, true, cdLo_Q_L, w.1, w.2.1, w.2.2.1, w.2.2.2, pLo_Q_L k⟩)
        (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_L_0 root2_Q_L Shards.M2D_Q_L_Tree.batches_lo_0
      Shards.M2D_Q_L_Tree.tree_lo_0 Shards.M2D_Q_L_Tree.hroot_lo_0 Shards.M2D_Q_L_Tree.hbatches_lo_0
      Shards.M2D_Q_L_Tree.htree_lo_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_L_1 root2_Q_L Shards.M2D_Q_L_Tree.batches_lo_1
      Shards.M2D_Q_L_Tree.tree_lo_1 Shards.M2D_Q_L_Tree.hroot_lo_1 Shards.M2D_Q_L_Tree.hbatches_lo_1
      Shards.M2D_Q_L_Tree.htree_lo_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_L_2 root2_Q_L Shards.M2D_Q_L_Tree.batches_lo_2
      Shards.M2D_Q_L_Tree.tree_lo_2 Shards.M2D_Q_L_Tree.hroot_lo_2 Shards.M2D_Q_L_Tree.hbatches_lo_2
      Shards.M2D_Q_L_Tree.htree_lo_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_L_3 root2_Q_L Shards.M2D_Q_L_Tree.batches_lo_3
      Shards.M2D_Q_L_Tree.tree_lo_3 Shards.M2D_Q_L_Tree.hroot_lo_3 Shards.M2D_Q_L_Tree.hbatches_lo_3
      Shards.M2D_Q_L_Tree.htree_lo_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_L_4 root2_Q_L Shards.M2D_Q_L_Tree.batches_lo_4
      Shards.M2D_Q_L_Tree.tree_lo_4 Shards.M2D_Q_L_Tree.hroot_lo_4 Shards.M2D_Q_L_Tree.hbatches_lo_4
      Shards.M2D_Q_L_Tree.htree_lo_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_L_5 root2_Q_L Shards.M2D_Q_L_Tree.batches_lo_5
      Shards.M2D_Q_L_Tree.tree_lo_5 Shards.M2D_Q_L_Tree.hroot_lo_5 Shards.M2D_Q_L_Tree.hbatches_lo_5
      Shards.M2D_Q_L_Tree.htree_lo_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_L_6 root2_Q_L Shards.M2D_Q_L_Tree.batches_lo_6
      Shards.M2D_Q_L_Tree.tree_lo_6 Shards.M2D_Q_L_Tree.hroot_lo_6 Shards.M2D_Q_L_Tree.hbatches_lo_6
      Shards.M2D_Q_L_Tree.htree_lo_6 y1 y4 h1l h1h h4l h4h

private theorem m2d_Q_L_hi : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_Q_L.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_Q_L.hi 0) : ℝ) →
    (qrToQ (root2_Q_L.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_Q_L.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pHi_Q_L k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨false, true, true, cdHi_Q_L, w.1, w.2.1, w.2.2.1, w.2.2.2, pHi_Q_L k⟩)
        (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_L_0 root2_Q_L Shards.M2D_Q_L_Tree.batches_hi_0
      Shards.M2D_Q_L_Tree.tree_hi_0 Shards.M2D_Q_L_Tree.hroot_hi_0 Shards.M2D_Q_L_Tree.hbatches_hi_0
      Shards.M2D_Q_L_Tree.htree_hi_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_L_1 root2_Q_L Shards.M2D_Q_L_Tree.batches_hi_1
      Shards.M2D_Q_L_Tree.tree_hi_1 Shards.M2D_Q_L_Tree.hroot_hi_1 Shards.M2D_Q_L_Tree.hbatches_hi_1
      Shards.M2D_Q_L_Tree.htree_hi_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_L_2 root2_Q_L Shards.M2D_Q_L_Tree.batches_hi_2
      Shards.M2D_Q_L_Tree.tree_hi_2 Shards.M2D_Q_L_Tree.hroot_hi_2 Shards.M2D_Q_L_Tree.hbatches_hi_2
      Shards.M2D_Q_L_Tree.htree_hi_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_L_3 root2_Q_L Shards.M2D_Q_L_Tree.batches_hi_3
      Shards.M2D_Q_L_Tree.tree_hi_3 Shards.M2D_Q_L_Tree.hroot_hi_3 Shards.M2D_Q_L_Tree.hbatches_hi_3
      Shards.M2D_Q_L_Tree.htree_hi_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_L_4 root2_Q_L Shards.M2D_Q_L_Tree.batches_hi_4
      Shards.M2D_Q_L_Tree.tree_hi_4 Shards.M2D_Q_L_Tree.hroot_hi_4 Shards.M2D_Q_L_Tree.hbatches_hi_4
      Shards.M2D_Q_L_Tree.htree_hi_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_L_5 root2_Q_L Shards.M2D_Q_L_Tree.batches_hi_5
      Shards.M2D_Q_L_Tree.tree_hi_5 Shards.M2D_Q_L_Tree.hroot_hi_5 Shards.M2D_Q_L_Tree.hbatches_hi_5
      Shards.M2D_Q_L_Tree.htree_hi_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_L_6 root2_Q_L Shards.M2D_Q_L_Tree.batches_hi_6
      Shards.M2D_Q_L_Tree.tree_hi_6 Shards.M2D_Q_L_Tree.hroot_hi_6 Shards.M2D_Q_L_Tree.hbatches_hi_6
      Shards.M2D_Q_L_Tree.htree_hi_6 y1 y4 h1l h1h h4l h4h

private theorem m2d_Q_H_lo : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_Q_H.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_Q_H.hi 0) : ℝ) →
    (qrToQ (root2_Q_H.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_Q_H.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pLo_Q_H k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨false, false, true, cdLo_Q_H, w.1, w.2.1, w.2.2.1, w.2.2.2, pLo_Q_H
        k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_H_0 root2_Q_H Shards.M2D_Q_H_Tree.batches_lo_0
      Shards.M2D_Q_H_Tree.tree_lo_0 Shards.M2D_Q_H_Tree.hroot_lo_0 Shards.M2D_Q_H_Tree.hbatches_lo_0
      Shards.M2D_Q_H_Tree.htree_lo_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_H_1 root2_Q_H Shards.M2D_Q_H_Tree.batches_lo_1
      Shards.M2D_Q_H_Tree.tree_lo_1 Shards.M2D_Q_H_Tree.hroot_lo_1 Shards.M2D_Q_H_Tree.hbatches_lo_1
      Shards.M2D_Q_H_Tree.htree_lo_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_H_2 root2_Q_H Shards.M2D_Q_H_Tree.batches_lo_2
      Shards.M2D_Q_H_Tree.tree_lo_2 Shards.M2D_Q_H_Tree.hroot_lo_2 Shards.M2D_Q_H_Tree.hbatches_lo_2
      Shards.M2D_Q_H_Tree.htree_lo_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_H_3 root2_Q_H Shards.M2D_Q_H_Tree.batches_lo_3
      Shards.M2D_Q_H_Tree.tree_lo_3 Shards.M2D_Q_H_Tree.hroot_lo_3 Shards.M2D_Q_H_Tree.hbatches_lo_3
      Shards.M2D_Q_H_Tree.htree_lo_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_H_4 root2_Q_H Shards.M2D_Q_H_Tree.batches_lo_4
      Shards.M2D_Q_H_Tree.tree_lo_4 Shards.M2D_Q_H_Tree.hroot_lo_4 Shards.M2D_Q_H_Tree.hbatches_lo_4
      Shards.M2D_Q_H_Tree.htree_lo_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_H_5 root2_Q_H Shards.M2D_Q_H_Tree.batches_lo_5
      Shards.M2D_Q_H_Tree.tree_lo_5 Shards.M2D_Q_H_Tree.hroot_lo_5 Shards.M2D_Q_H_Tree.hbatches_lo_5
      Shards.M2D_Q_H_Tree.htree_lo_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_H_6 root2_Q_H Shards.M2D_Q_H_Tree.batches_lo_6
      Shards.M2D_Q_H_Tree.tree_lo_6 Shards.M2D_Q_H_Tree.hroot_lo_6 Shards.M2D_Q_H_Tree.hbatches_lo_6
      Shards.M2D_Q_H_Tree.htree_lo_6 y1 y4 h1l h1h h4l h4h

private theorem m2d_Q_H_hi : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_Q_H.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_Q_H.hi 0) : ℝ) →
    (qrToQ (root2_Q_H.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_Q_H.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pHi_Q_H k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨false, false, true, cdHi_Q_H, w.1, w.2.1, w.2.2.1, w.2.2.2, pHi_Q_H
        k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_H_0 root2_Q_H Shards.M2D_Q_H_Tree.batches_hi_0
      Shards.M2D_Q_H_Tree.tree_hi_0 Shards.M2D_Q_H_Tree.hroot_hi_0 Shards.M2D_Q_H_Tree.hbatches_hi_0
      Shards.M2D_Q_H_Tree.htree_hi_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_H_1 root2_Q_H Shards.M2D_Q_H_Tree.batches_hi_1
      Shards.M2D_Q_H_Tree.tree_hi_1 Shards.M2D_Q_H_Tree.hroot_hi_1 Shards.M2D_Q_H_Tree.hbatches_hi_1
      Shards.M2D_Q_H_Tree.htree_hi_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_H_2 root2_Q_H Shards.M2D_Q_H_Tree.batches_hi_2
      Shards.M2D_Q_H_Tree.tree_hi_2 Shards.M2D_Q_H_Tree.hroot_hi_2 Shards.M2D_Q_H_Tree.hbatches_hi_2
      Shards.M2D_Q_H_Tree.htree_hi_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_H_3 root2_Q_H Shards.M2D_Q_H_Tree.batches_hi_3
      Shards.M2D_Q_H_Tree.tree_hi_3 Shards.M2D_Q_H_Tree.hroot_hi_3 Shards.M2D_Q_H_Tree.hbatches_hi_3
      Shards.M2D_Q_H_Tree.htree_hi_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_H_4 root2_Q_H Shards.M2D_Q_H_Tree.batches_hi_4
      Shards.M2D_Q_H_Tree.tree_hi_4 Shards.M2D_Q_H_Tree.hroot_hi_4 Shards.M2D_Q_H_Tree.hbatches_hi_4
      Shards.M2D_Q_H_Tree.htree_hi_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_H_5 root2_Q_H Shards.M2D_Q_H_Tree.batches_hi_5
      Shards.M2D_Q_H_Tree.tree_hi_5 Shards.M2D_Q_H_Tree.hroot_hi_5 Shards.M2D_Q_H_Tree.hbatches_hi_5
      Shards.M2D_Q_H_Tree.htree_hi_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_H_6 root2_Q_H Shards.M2D_Q_H_Tree.batches_hi_6
      Shards.M2D_Q_H_Tree.tree_hi_6 Shards.M2D_Q_H_Tree.hroot_hi_6 Shards.M2D_Q_H_Tree.hbatches_hi_6
      Shards.M2D_Q_H_Tree.htree_hi_6 y1 y4 h1l h1h h4l h4h

/-- **Master Theorem M1a (`Q_L`)**: covers all 24 quarter slices with `y1 ∈ [2.4635, 2.52]`. -/
theorem master_Q_L {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLo_Q_L cdHi_Q_L pLo_Q_L pHi_Q_L false cB cA cBb cC a1 b1 a4 b4 =
      true)
    (hsub1 : (qrToQ (root2_Q_L.lo 0) : ℝ) ≤ (qrToQ a1 : ℝ) ∧ (qrToQ b1 : ℝ) ≤ (qrToQ (root2_Q_L.hi
      0) : ℝ))
    (hsub4 : (qrToQ (root2_Q_L.lo 1) : ℝ) ≤ (qrToQ a4 : ℝ) ∧ (qrToQ b4 : ℝ) ≤ (qrToQ (root2_Q_L.hi
      1) : ℝ))
    {x : Fin 6 → ℝ}
    (hx0 : (qrToQ a1 : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ b1 : ℝ))
    (hx1 : (qrToQ wLoQR : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ wHiQR : ℝ))
    (hx2 : (qrToQ wLoQR : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ wHiQR : ℝ))
    (hx3 : (qrToQ a4 : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ b4 : ℝ))
    (hx4 : (qrToQ wLoQR : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ wHiQR : ℝ))
    (hx5 : (qrToQ wLoQR : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ wHiQR : ℝ)) :
    0 < oxGenFCfg ⟨false, false, vec6 true true true true true true, cB, cA, cBb, cC⟩ x :=
  master_d2_regime_close false true true root_QH_L_merged_d2_lo root2_Q_L
    cdLo_Q_L cdHi_Q_L pLo_Q_L pHi_Q_L cfg_QH_L_merged_d2_lo cfg_QH_L_merged_d2_hi
    (rootB_of_d2 rfl Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_lo_Tree.hrootB)
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    (by dsimp [cfg_QH_L_merged_d2_lo, cdLo_Q_L]; simp only [qrToQ_eq_div]; norm_num)
    (by dsimp [cfg_QH_L_merged_d2_hi, cdHi_Q_L]; simp only [qrToQ_eq_div]; norm_num)
    ⟨rfl, rfl,
      by dsimp [root_QH_L_merged_d2_lo, root2_Q_L, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num,
      by dsimp [root_QH_L_merged_d2_lo, root2_Q_L, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num⟩
    d2_QH_L_lo d2_QH_L_hi m2d_Q_L_lo m2d_Q_L_hi
    hbern hsub1 hsub4 hx0 hx1 hx2 hx3 hx4 hx5

/-- **Master Theorem M1b (`Q_H`)**: covers all 114 quarter slices with `y1 ∈ [2.52, 2.6508]`. -/
theorem master_Q_H {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLo_Q_H cdHi_Q_H pLo_Q_H pHi_Q_H false cB cA cBb cC a1 b1 a4 b4 =
      true)
    (hsub1 : (qrToQ (root2_Q_H.lo 0) : ℝ) ≤ (qrToQ a1 : ℝ) ∧ (qrToQ b1 : ℝ) ≤ (qrToQ (root2_Q_H.hi
      0) : ℝ))
    (hsub4 : (qrToQ (root2_Q_H.lo 1) : ℝ) ≤ (qrToQ a4 : ℝ) ∧ (qrToQ b4 : ℝ) ≤ (qrToQ (root2_Q_H.hi
      1) : ℝ))
    {x : Fin 6 → ℝ}
    (hx0 : (qrToQ a1 : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ b1 : ℝ))
    (hx1 : (qrToQ wLoQR : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ wHiQR : ℝ))
    (hx2 : (qrToQ wLoQR : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ wHiQR : ℝ))
    (hx3 : (qrToQ a4 : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ b4 : ℝ))
    (hx4 : (qrToQ wLoQR : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ wHiQR : ℝ))
    (hx5 : (qrToQ wLoQR : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ wHiQR : ℝ)) :
    0 < oxGenFCfg ⟨false, false, vec6 false true true true true true, cB, cA, cBb, cC⟩ x :=
  master_d2_regime_close false false true root_QH_H_merged_d2_lo root2_Q_H
    cdLo_Q_H cdHi_Q_H pLo_Q_H pHi_Q_H cfg_QH_H_merged_d2_lo cfg_QH_H_merged_d2_hi
    (rootB_of_d2 rfl Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_Tree.hrootB)
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    (by dsimp [cfg_QH_H_merged_d2_lo, cdLo_Q_H]; simp only [qrToQ_eq_div]; norm_num)
    (by dsimp [cfg_QH_H_merged_d2_hi, cdHi_Q_H]; simp only [qrToQ_eq_div]; norm_num)
    ⟨rfl, rfl,
      by dsimp [root_QH_H_merged_d2_lo, root2_Q_H, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num,
      by dsimp [root_QH_H_merged_d2_lo, root2_Q_H, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num⟩
    d2_QH_H_lo d2_QH_H_hi m2d_Q_H_lo m2d_Q_H_hi
    hbern hsub1 hsub4 hx0 hx1 hx2 hx3 hx4 hx5

end Kepler.Nli.OxCompact.Masters
