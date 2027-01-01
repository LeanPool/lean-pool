/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.MasterCommon
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.WingAA1Sound
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.Shards.M34FastTrees
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.Shards.WingHHHNegD2Tree
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.Shards.M2DHHHNegTree

/-!
# Master M3

Kepler.Nli.OxCompact.Masters.MasterM3 — Master Theorem M3 (`H_y4 ≥ 2·h0, B < 0`: `H_LH_neg` 1 slice
+ `H_HH_neg` 17 slices = 18 slices).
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

theorem d2_H_LH_neg_lo : ∀ x, (tBox rootHLHNegD2Lo).mem x → 0 < oxD2WingTarget
  cfgHLHNegD2Lo x :=
  oxD2Wing_pos_of_aa1_tree cfgHLHNegD2Lo rootHLHNegD2Lo
    Shards.WingHLHNegD2Tree.treeHLHNegD2Lo
      Shards.WingHLHNegD2Tree.htree_H_LH_neg_d2_lo

theorem d2_H_LH_neg_hi : ∀ x, (tBox rootHLHNegD2Hi).mem x → 0 < oxD2WingTarget
  cfgHLHNegD2Hi x :=
  oxD2Wing_pos_of_aa1_tree cfgHLHNegD2Hi rootHLHNegD2Hi
    Shards.WingHLHNegD2Tree.treeHLHNegD2Hi
      Shards.WingHLHNegD2Tree.htree_H_LH_neg_d2_hi

theorem d2_H_HH_neg_lo : ∀ x, (tBox rootHHHNegD2Lo).mem x → 0 < oxD2WingTarget
  cfgHHHNegD2Lo x :=
  oxD2Wing_pos_of_aa1_tree cfgHHHNegD2Lo rootHHHNegD2Lo
    Shards.WingHHHNegD2Tree.treeHHHNegD2Lo
      Shards.WingHHHNegD2Tree.htree_H_HH_neg_d2_lo

theorem d2_H_HH_neg_hi : ∀ x, (tBox rootHHHNegD2Hi).mem x → 0 < oxD2WingTarget
  cfgHHHNegD2Hi x :=
  oxD2Wing_pos_of_aa1_tree cfgHHHNegD2Hi rootHHHNegD2Hi
    Shards.WingHHHNegD2Tree.treeHHHNegD2Hi
      Shards.WingHHHNegD2Tree.htree_H_HH_neg_d2_hi

private theorem m2d_H_LH_neg_lo : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2HLHNeg.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2HLHNeg.hi 0) : ℝ) →
    (qrToQ (root2HLHNeg.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2HLHNeg.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pLoHLHNeg k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, true, false, cdLoHLHNeg, w.1, w.2.1, w.2.2.1, w.2.2.2,
        pLoHLHNeg k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgLoHLHNeg0 root2HLHNeg
      Shards.M2DHLHNegTree.batchesLo0 Shards.M2DHLHNegTree.treeLo0
      Shards.M2DHLHNegTree.hroot_lo_0 Shards.M2DHLHNegTree.hbatches_lo_0
      Shards.M2DHLHNegTree.htree_lo_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_LH_neg_1 root2HLHNeg
      Shards.M2DHLHNegTree.batches_lo_1 Shards.M2DHLHNegTree.tree_lo_1
      Shards.M2DHLHNegTree.hroot_lo_1 Shards.M2DHLHNegTree.hbatches_lo_1
      Shards.M2DHLHNegTree.htree_lo_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_LH_neg_2 root2HLHNeg
      Shards.M2DHLHNegTree.batches_lo_2 Shards.M2DHLHNegTree.tree_lo_2
      Shards.M2DHLHNegTree.hroot_lo_2 Shards.M2DHLHNegTree.hbatches_lo_2
      Shards.M2DHLHNegTree.htree_lo_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoHLHNeg3 root2HLHNeg
      Shards.M2DHLHNegTree.batchesLo3 Shards.M2DHLHNegTree.treeLo3
      Shards.M2DHLHNegTree.hroot_lo_3 Shards.M2DHLHNegTree.hbatches_lo_3
      Shards.M2DHLHNegTree.htree_lo_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoHLHNeg4 root2HLHNeg
      Shards.M2DHLHNegTree.batchesLo4 Shards.M2DHLHNegTree.treeLo4
      Shards.M2DHLHNegTree.hroot_lo_4 Shards.M2DHLHNegTree.hbatches_lo_4
      Shards.M2DHLHNegTree.htree_lo_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoHLHNeg5 root2HLHNeg
      Shards.M2DHLHNegTree.batchesLo5 Shards.M2DHLHNegTree.treeLo5
      Shards.M2DHLHNegTree.hroot_lo_5 Shards.M2DHLHNegTree.hbatches_lo_5
      Shards.M2DHLHNegTree.htree_lo_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoHLHNeg6 root2HLHNeg
      Shards.M2DHLHNegTree.batchesLo6 Shards.M2DHLHNegTree.treeLo6
      Shards.M2DHLHNegTree.hroot_lo_6 Shards.M2DHLHNegTree.hbatches_lo_6
      Shards.M2DHLHNegTree.htree_lo_6 y1 y4 h1l h1h h4l h4h

private theorem m2d_H_LH_neg_hi : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2HLHNeg.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2HLHNeg.hi 0) : ℝ) →
    (qrToQ (root2HLHNeg.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2HLHNeg.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pHiHLHNeg k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, true, false, cdHiHLHNeg, w.1, w.2.1, w.2.2.1, w.2.2.2,
        pHiHLHNeg k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgHiHLHNeg0 root2HLHNeg
      Shards.M2DHLHNegTree.batchesHi0 Shards.M2DHLHNegTree.treeHi0
      Shards.M2DHLHNegTree.hroot_hi_0 Shards.M2DHLHNegTree.hbatches_hi_0
      Shards.M2DHLHNegTree.htree_hi_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_LH_neg_1 root2HLHNeg
      Shards.M2DHLHNegTree.batches_hi_1 Shards.M2DHLHNegTree.tree_hi_1
      Shards.M2DHLHNegTree.hroot_hi_1 Shards.M2DHLHNegTree.hbatches_hi_1
      Shards.M2DHLHNegTree.htree_hi_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_LH_neg_2 root2HLHNeg
      Shards.M2DHLHNegTree.batches_hi_2 Shards.M2DHLHNegTree.tree_hi_2
      Shards.M2DHLHNegTree.hroot_hi_2 Shards.M2DHLHNegTree.hbatches_hi_2
      Shards.M2DHLHNegTree.htree_hi_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiHLHNeg3 root2HLHNeg
      Shards.M2DHLHNegTree.batchesHi3 Shards.M2DHLHNegTree.treeHi3
      Shards.M2DHLHNegTree.hroot_hi_3 Shards.M2DHLHNegTree.hbatches_hi_3
      Shards.M2DHLHNegTree.htree_hi_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiHLHNeg4 root2HLHNeg
      Shards.M2DHLHNegTree.batchesHi4 Shards.M2DHLHNegTree.treeHi4
      Shards.M2DHLHNegTree.hroot_hi_4 Shards.M2DHLHNegTree.hbatches_hi_4
      Shards.M2DHLHNegTree.htree_hi_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiHLHNeg5 root2HLHNeg
      Shards.M2DHLHNegTree.batchesHi5 Shards.M2DHLHNegTree.treeHi5
      Shards.M2DHLHNegTree.hroot_hi_5 Shards.M2DHLHNegTree.hbatches_hi_5
      Shards.M2DHLHNegTree.htree_hi_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiHLHNeg6 root2HLHNeg
      Shards.M2DHLHNegTree.batchesHi6 Shards.M2DHLHNegTree.treeHi6
      Shards.M2DHLHNegTree.hroot_hi_6 Shards.M2DHLHNegTree.hbatches_hi_6
      Shards.M2DHLHNegTree.htree_hi_6 y1 y4 h1l h1h h4l h4h

private theorem m2d_H_HH_neg_lo : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2HHHNeg.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2HHHNeg.hi 0) : ℝ) →
    (qrToQ (root2HHHNeg.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2HHHNeg.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pLoHHHNeg k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, false, false, cdLoHHHNeg, w.1, w.2.1, w.2.2.1, w.2.2.2,
        pLoHHHNeg k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgLoHHHNeg0 root2HHHNeg
      Shards.M2DHHHNegTree.batchesLo0 Shards.M2DHHHNegTree.treeLo0
      Shards.M2DHHHNegTree.hroot_lo_0 Shards.M2DHHHNegTree.hbatches_lo_0
      Shards.M2DHHHNegTree.htree_lo_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_HH_neg_1 root2HHHNeg
      Shards.M2DHHHNegTree.batches_lo_1 Shards.M2DHHHNegTree.tree_lo_1
      Shards.M2DHHHNegTree.hroot_lo_1 Shards.M2DHHHNegTree.hbatches_lo_1
      Shards.M2DHHHNegTree.htree_lo_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_HH_neg_2 root2HHHNeg
      Shards.M2DHHHNegTree.batches_lo_2 Shards.M2DHHHNegTree.tree_lo_2
      Shards.M2DHHHNegTree.hroot_lo_2 Shards.M2DHHHNegTree.hbatches_lo_2
      Shards.M2DHHHNegTree.htree_lo_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoHHHNeg3 root2HHHNeg
      Shards.M2DHHHNegTree.batchesLo3 Shards.M2DHHHNegTree.treeLo3
      Shards.M2DHHHNegTree.hroot_lo_3 Shards.M2DHHHNegTree.hbatches_lo_3
      Shards.M2DHHHNegTree.htree_lo_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoHHHNeg4 root2HHHNeg
      Shards.M2DHHHNegTree.batchesLo4 Shards.M2DHHHNegTree.treeLo4
      Shards.M2DHHHNegTree.hroot_lo_4 Shards.M2DHHHNegTree.hbatches_lo_4
      Shards.M2DHHHNegTree.htree_lo_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoHHHNeg5 root2HHHNeg
      Shards.M2DHHHNegTree.batchesLo5 Shards.M2DHHHNegTree.treeLo5
      Shards.M2DHHHNegTree.hroot_lo_5 Shards.M2DHHHNegTree.hbatches_lo_5
      Shards.M2DHHHNegTree.htree_lo_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLoHHHNeg6 root2HHHNeg
      Shards.M2DHHHNegTree.batchesLo6 Shards.M2DHHHNegTree.treeLo6
      Shards.M2DHHHNegTree.hroot_lo_6 Shards.M2DHHHNegTree.hbatches_lo_6
      Shards.M2DHHHNegTree.htree_lo_6 y1 y4 h1l h1h h4l h4h

private theorem m2d_H_HH_neg_hi : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2HHHNeg.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2HHHNeg.hi 0) : ℝ) →
    (qrToQ (root2HHHNeg.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2HHHNeg.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pHiHHHNeg k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, false, false, cdHiHHHNeg, w.1, w.2.1, w.2.2.1, w.2.2.2,
        pHiHHHNeg k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgHiHHHNeg0 root2HHHNeg
      Shards.M2DHHHNegTree.batchesHi0 Shards.M2DHHHNegTree.treeHi0
      Shards.M2DHHHNegTree.hroot_hi_0 Shards.M2DHHHNegTree.hbatches_hi_0
      Shards.M2DHHHNegTree.htree_hi_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_HH_neg_1 root2HHHNeg
      Shards.M2DHHHNegTree.batches_hi_1 Shards.M2DHHHNegTree.tree_hi_1
      Shards.M2DHHHNegTree.hroot_hi_1 Shards.M2DHHHNegTree.hbatches_hi_1
      Shards.M2DHHHNegTree.htree_hi_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_HH_neg_2 root2HHHNeg
      Shards.M2DHHHNegTree.batches_hi_2 Shards.M2DHHHNegTree.tree_hi_2
      Shards.M2DHHHNegTree.hroot_hi_2 Shards.M2DHHHNegTree.hbatches_hi_2
      Shards.M2DHHHNegTree.htree_hi_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiHHHNeg3 root2HHHNeg
      Shards.M2DHHHNegTree.batchesHi3 Shards.M2DHHHNegTree.treeHi3
      Shards.M2DHHHNegTree.hroot_hi_3 Shards.M2DHHHNegTree.hbatches_hi_3
      Shards.M2DHHHNegTree.htree_hi_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiHHHNeg4 root2HHHNeg
      Shards.M2DHHHNegTree.batchesHi4 Shards.M2DHHHNegTree.treeHi4
      Shards.M2DHHHNegTree.hroot_hi_4 Shards.M2DHHHNegTree.hbatches_hi_4
      Shards.M2DHHHNegTree.htree_hi_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiHHHNeg5 root2HHHNeg
      Shards.M2DHHHNegTree.batchesHi5 Shards.M2DHHHNegTree.treeHi5
      Shards.M2DHHHNegTree.hroot_hi_5 Shards.M2DHHHNegTree.hbatches_hi_5
      Shards.M2DHHHNegTree.htree_hi_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHiHHHNeg6 root2HHHNeg
      Shards.M2DHHHNegTree.batchesHi6 Shards.M2DHHHNegTree.treeHi6
      Shards.M2DHHHNegTree.hroot_hi_6 Shards.M2DHHHNegTree.hbatches_hi_6
      Shards.M2DHHHNegTree.htree_hi_6 y1 y4 h1l h1h h4l h4h

/-- **Master Theorem M3a (`H_LH_neg`)**: covers `nliOx3q1h_n1_i3` (`y1 ≤ 2·h0 ≤ y4`, `B < 0`). -/
theorem master_H_LH_neg {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLoHLHNeg cdHiHLHNeg pLoHLHNeg pHiHLHNeg true cB cA cBb
      cC a1 b1 a4 b4 = true)
    (hsub1 : (qrToQ (root2HLHNeg.lo 0) : ℝ) ≤ (qrToQ a1 : ℝ) ∧ (qrToQ b1 : ℝ) ≤ (qrToQ
      (root2HLHNeg.hi 0) : ℝ))
    (hsub4 : (qrToQ (root2HLHNeg.lo 1) : ℝ) ≤ (qrToQ a4 : ℝ) ∧ (qrToQ b4 : ℝ) ≤ (qrToQ
      (root2HLHNeg.hi 1) : ℝ))
    {x : Fin 6 → ℝ}
    (hx0 : (qrToQ a1 : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ b1 : ℝ))
    (hx1 : (qrToQ wLoQR : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ wHiQR : ℝ))
    (hx2 : (qrToQ wLoQR : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ wHiQR : ℝ))
    (hx3 : (qrToQ a4 : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ b4 : ℝ))
    (hx4 : (qrToQ wLoQR : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ wHiQR : ℝ))
    (hx5 : (qrToQ wLoQR : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ wHiQR : ℝ)) :
    0 < oxGenFCfg ⟨true, true, vec6 true true true false true true, cB, cA, cBb, cC⟩ x :=
  master_d2_regime_close true true false rootHLHNegD2Lo root2HLHNeg
    cdLoHLHNeg cdHiHLHNeg pLoHLHNeg pHiHLHNeg cfgHLHNegD2Lo cfgHLHNegD2Hi
    (rootB_of_d2 rfl
      Kepler.Nli.OxCompact.Masters.Shards.WingHLHNegD2Tree.hrootB_H_LH_neg_d2_lo)
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    (by dsimp [cfgHLHNegD2Lo, cdLoHLHNeg]; simp only [qrToQ_eq_div]; norm_num)
    (by dsimp [cfgHLHNegD2Hi, cdHiHLHNeg]; simp only [qrToQ_eq_div]; norm_num)
    ⟨rfl, rfl,
      by
        dsimp [rootHLHNegD2Lo, root2HLHNeg, vec6, vec2]
        simp only [qrToQ_eq_div]
        norm_num,
      by
        dsimp [rootHLHNegD2Lo, root2HLHNeg, vec6, vec2]
        simp only [qrToQ_eq_div]
        norm_num⟩
    d2_H_LH_neg_lo d2_H_LH_neg_hi m2d_H_LH_neg_lo m2d_H_LH_neg_hi
    hbern hsub1 hsub4 hx0 hx1 hx2 hx3 hx4 hx5

/-- **Master Theorem M3b (`H_HH_neg`)**: covers all 17 half-quarter slices with `y1, y4 ≥ 2·h0`, `B
< 0`. -/
theorem master_H_HH_neg {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLoHHHNeg cdHiHHHNeg pLoHHHNeg pHiHHHNeg true cB cA cBb
      cC a1 b1 a4 b4 = true)
    (hsub1 : (qrToQ (root2HHHNeg.lo 0) : ℝ) ≤ (qrToQ a1 : ℝ) ∧ (qrToQ b1 : ℝ) ≤ (qrToQ
      (root2HHHNeg.hi 0) : ℝ))
    (hsub4 : (qrToQ (root2HHHNeg.lo 1) : ℝ) ≤ (qrToQ a4 : ℝ) ∧ (qrToQ b4 : ℝ) ≤ (qrToQ
      (root2HHHNeg.hi 1) : ℝ))
    {x : Fin 6 → ℝ}
    (hx0 : (qrToQ a1 : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ b1 : ℝ))
    (hx1 : (qrToQ wLoQR : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ wHiQR : ℝ))
    (hx2 : (qrToQ wLoQR : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ wHiQR : ℝ))
    (hx3 : (qrToQ a4 : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ b4 : ℝ))
    (hx4 : (qrToQ wLoQR : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ wHiQR : ℝ))
    (hx5 : (qrToQ wLoQR : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ wHiQR : ℝ)) :
    0 < oxGenFCfg ⟨true, true, vec6 false true true false true true, cB, cA, cBb, cC⟩ x :=
  master_d2_regime_close true false false rootHHHNegD2Lo root2HHHNeg
    cdLoHHHNeg cdHiHHHNeg pLoHHHNeg pHiHHHNeg cfgHHHNegD2Lo cfgHHHNegD2Hi
    (rootB_of_d2 rfl
      Kepler.Nli.OxCompact.Masters.Shards.WingHHHNegD2Tree.hrootB_H_HH_neg_d2_lo)
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    (by dsimp [cfgHHHNegD2Lo, cdLoHHHNeg]; simp only [qrToQ_eq_div]; norm_num)
    (by dsimp [cfgHHHNegD2Hi, cdHiHHHNeg]; simp only [qrToQ_eq_div]; norm_num)
    ⟨rfl, rfl,
      by
        dsimp [rootHHHNegD2Lo, root2HHHNeg, vec6, vec2]
        simp only [qrToQ_eq_div]
        norm_num,
      by
        dsimp [rootHHHNegD2Lo, root2HHHNeg, vec6, vec2]
        simp only [qrToQ_eq_div]
        norm_num⟩
    d2_H_HH_neg_lo d2_H_HH_neg_hi m2d_H_HH_neg_lo m2d_H_HH_neg_hi
    hbern hsub1 hsub4 hx0 hx1 hx2 hx3 hx4 hx5

end Kepler.Nli.OxCompact.Masters
