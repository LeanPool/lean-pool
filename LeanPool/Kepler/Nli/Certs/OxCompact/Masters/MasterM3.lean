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

theorem d2_H_LH_neg_lo : ∀ x, (tBox root_H_LH_neg_d2_lo).mem x → 0 < oxD2WingTarget
  cfg_H_LH_neg_d2_lo x :=
  oxD2Wing_pos_of_aa1_tree cfg_H_LH_neg_d2_lo root_H_LH_neg_d2_lo
    Shards.Wing_H_LH_neg_d2_Tree.tree_H_LH_neg_d2_lo
      Shards.Wing_H_LH_neg_d2_Tree.htree_H_LH_neg_d2_lo

theorem d2_H_LH_neg_hi : ∀ x, (tBox root_H_LH_neg_d2_hi).mem x → 0 < oxD2WingTarget
  cfg_H_LH_neg_d2_hi x :=
  oxD2Wing_pos_of_aa1_tree cfg_H_LH_neg_d2_hi root_H_LH_neg_d2_hi
    Shards.Wing_H_LH_neg_d2_Tree.tree_H_LH_neg_d2_hi
      Shards.Wing_H_LH_neg_d2_Tree.htree_H_LH_neg_d2_hi

theorem d2_H_HH_neg_lo : ∀ x, (tBox root_H_HH_neg_d2_lo).mem x → 0 < oxD2WingTarget
  cfg_H_HH_neg_d2_lo x :=
  oxD2Wing_pos_of_aa1_tree cfg_H_HH_neg_d2_lo root_H_HH_neg_d2_lo
    Shards.Wing_H_HH_neg_d2_Tree.tree_H_HH_neg_d2_lo
      Shards.Wing_H_HH_neg_d2_Tree.htree_H_HH_neg_d2_lo

theorem d2_H_HH_neg_hi : ∀ x, (tBox root_H_HH_neg_d2_hi).mem x → 0 < oxD2WingTarget
  cfg_H_HH_neg_d2_hi x :=
  oxD2Wing_pos_of_aa1_tree cfg_H_HH_neg_d2_hi root_H_HH_neg_d2_hi
    Shards.Wing_H_HH_neg_d2_Tree.tree_H_HH_neg_d2_hi
      Shards.Wing_H_HH_neg_d2_Tree.htree_H_HH_neg_d2_hi

private theorem m2d_H_LH_neg_lo : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_H_LH_neg.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_H_LH_neg.hi 0) : ℝ) →
    (qrToQ (root2_H_LH_neg.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_H_LH_neg.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pLo_H_LH_neg k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, true, false, cdLo_H_LH_neg, w.1, w.2.1, w.2.2.1, w.2.2.2,
        pLo_H_LH_neg k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_LH_neg_0 root2_H_LH_neg
      Shards.M2D_H_LH_neg_Tree.batches_lo_0 Shards.M2D_H_LH_neg_Tree.tree_lo_0
      Shards.M2D_H_LH_neg_Tree.hroot_lo_0 Shards.M2D_H_LH_neg_Tree.hbatches_lo_0
      Shards.M2D_H_LH_neg_Tree.htree_lo_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_LH_neg_1 root2_H_LH_neg
      Shards.M2D_H_LH_neg_Tree.batches_lo_1 Shards.M2D_H_LH_neg_Tree.tree_lo_1
      Shards.M2D_H_LH_neg_Tree.hroot_lo_1 Shards.M2D_H_LH_neg_Tree.hbatches_lo_1
      Shards.M2D_H_LH_neg_Tree.htree_lo_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_LH_neg_2 root2_H_LH_neg
      Shards.M2D_H_LH_neg_Tree.batches_lo_2 Shards.M2D_H_LH_neg_Tree.tree_lo_2
      Shards.M2D_H_LH_neg_Tree.hroot_lo_2 Shards.M2D_H_LH_neg_Tree.hbatches_lo_2
      Shards.M2D_H_LH_neg_Tree.htree_lo_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_LH_neg_3 root2_H_LH_neg
      Shards.M2D_H_LH_neg_Tree.batches_lo_3 Shards.M2D_H_LH_neg_Tree.tree_lo_3
      Shards.M2D_H_LH_neg_Tree.hroot_lo_3 Shards.M2D_H_LH_neg_Tree.hbatches_lo_3
      Shards.M2D_H_LH_neg_Tree.htree_lo_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_LH_neg_4 root2_H_LH_neg
      Shards.M2D_H_LH_neg_Tree.batches_lo_4 Shards.M2D_H_LH_neg_Tree.tree_lo_4
      Shards.M2D_H_LH_neg_Tree.hroot_lo_4 Shards.M2D_H_LH_neg_Tree.hbatches_lo_4
      Shards.M2D_H_LH_neg_Tree.htree_lo_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_LH_neg_5 root2_H_LH_neg
      Shards.M2D_H_LH_neg_Tree.batches_lo_5 Shards.M2D_H_LH_neg_Tree.tree_lo_5
      Shards.M2D_H_LH_neg_Tree.hroot_lo_5 Shards.M2D_H_LH_neg_Tree.hbatches_lo_5
      Shards.M2D_H_LH_neg_Tree.htree_lo_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_LH_neg_6 root2_H_LH_neg
      Shards.M2D_H_LH_neg_Tree.batches_lo_6 Shards.M2D_H_LH_neg_Tree.tree_lo_6
      Shards.M2D_H_LH_neg_Tree.hroot_lo_6 Shards.M2D_H_LH_neg_Tree.hbatches_lo_6
      Shards.M2D_H_LH_neg_Tree.htree_lo_6 y1 y4 h1l h1h h4l h4h

private theorem m2d_H_LH_neg_hi : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_H_LH_neg.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_H_LH_neg.hi 0) : ℝ) →
    (qrToQ (root2_H_LH_neg.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_H_LH_neg.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pHi_H_LH_neg k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, true, false, cdHi_H_LH_neg, w.1, w.2.1, w.2.2.1, w.2.2.2,
        pHi_H_LH_neg k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_LH_neg_0 root2_H_LH_neg
      Shards.M2D_H_LH_neg_Tree.batches_hi_0 Shards.M2D_H_LH_neg_Tree.tree_hi_0
      Shards.M2D_H_LH_neg_Tree.hroot_hi_0 Shards.M2D_H_LH_neg_Tree.hbatches_hi_0
      Shards.M2D_H_LH_neg_Tree.htree_hi_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_LH_neg_1 root2_H_LH_neg
      Shards.M2D_H_LH_neg_Tree.batches_hi_1 Shards.M2D_H_LH_neg_Tree.tree_hi_1
      Shards.M2D_H_LH_neg_Tree.hroot_hi_1 Shards.M2D_H_LH_neg_Tree.hbatches_hi_1
      Shards.M2D_H_LH_neg_Tree.htree_hi_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_LH_neg_2 root2_H_LH_neg
      Shards.M2D_H_LH_neg_Tree.batches_hi_2 Shards.M2D_H_LH_neg_Tree.tree_hi_2
      Shards.M2D_H_LH_neg_Tree.hroot_hi_2 Shards.M2D_H_LH_neg_Tree.hbatches_hi_2
      Shards.M2D_H_LH_neg_Tree.htree_hi_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_LH_neg_3 root2_H_LH_neg
      Shards.M2D_H_LH_neg_Tree.batches_hi_3 Shards.M2D_H_LH_neg_Tree.tree_hi_3
      Shards.M2D_H_LH_neg_Tree.hroot_hi_3 Shards.M2D_H_LH_neg_Tree.hbatches_hi_3
      Shards.M2D_H_LH_neg_Tree.htree_hi_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_LH_neg_4 root2_H_LH_neg
      Shards.M2D_H_LH_neg_Tree.batches_hi_4 Shards.M2D_H_LH_neg_Tree.tree_hi_4
      Shards.M2D_H_LH_neg_Tree.hroot_hi_4 Shards.M2D_H_LH_neg_Tree.hbatches_hi_4
      Shards.M2D_H_LH_neg_Tree.htree_hi_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_LH_neg_5 root2_H_LH_neg
      Shards.M2D_H_LH_neg_Tree.batches_hi_5 Shards.M2D_H_LH_neg_Tree.tree_hi_5
      Shards.M2D_H_LH_neg_Tree.hroot_hi_5 Shards.M2D_H_LH_neg_Tree.hbatches_hi_5
      Shards.M2D_H_LH_neg_Tree.htree_hi_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_LH_neg_6 root2_H_LH_neg
      Shards.M2D_H_LH_neg_Tree.batches_hi_6 Shards.M2D_H_LH_neg_Tree.tree_hi_6
      Shards.M2D_H_LH_neg_Tree.hroot_hi_6 Shards.M2D_H_LH_neg_Tree.hbatches_hi_6
      Shards.M2D_H_LH_neg_Tree.htree_hi_6 y1 y4 h1l h1h h4l h4h

private theorem m2d_H_HH_neg_lo : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_H_HH_neg.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_H_HH_neg.hi 0) : ℝ) →
    (qrToQ (root2_H_HH_neg.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_H_HH_neg.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pLo_H_HH_neg k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, false, false, cdLo_H_HH_neg, w.1, w.2.1, w.2.2.1, w.2.2.2,
        pLo_H_HH_neg k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_HH_neg_0 root2_H_HH_neg
      Shards.M2D_H_HH_neg_Tree.batches_lo_0 Shards.M2D_H_HH_neg_Tree.tree_lo_0
      Shards.M2D_H_HH_neg_Tree.hroot_lo_0 Shards.M2D_H_HH_neg_Tree.hbatches_lo_0
      Shards.M2D_H_HH_neg_Tree.htree_lo_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_HH_neg_1 root2_H_HH_neg
      Shards.M2D_H_HH_neg_Tree.batches_lo_1 Shards.M2D_H_HH_neg_Tree.tree_lo_1
      Shards.M2D_H_HH_neg_Tree.hroot_lo_1 Shards.M2D_H_HH_neg_Tree.hbatches_lo_1
      Shards.M2D_H_HH_neg_Tree.htree_lo_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_HH_neg_2 root2_H_HH_neg
      Shards.M2D_H_HH_neg_Tree.batches_lo_2 Shards.M2D_H_HH_neg_Tree.tree_lo_2
      Shards.M2D_H_HH_neg_Tree.hroot_lo_2 Shards.M2D_H_HH_neg_Tree.hbatches_lo_2
      Shards.M2D_H_HH_neg_Tree.htree_lo_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_HH_neg_3 root2_H_HH_neg
      Shards.M2D_H_HH_neg_Tree.batches_lo_3 Shards.M2D_H_HH_neg_Tree.tree_lo_3
      Shards.M2D_H_HH_neg_Tree.hroot_lo_3 Shards.M2D_H_HH_neg_Tree.hbatches_lo_3
      Shards.M2D_H_HH_neg_Tree.htree_lo_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_HH_neg_4 root2_H_HH_neg
      Shards.M2D_H_HH_neg_Tree.batches_lo_4 Shards.M2D_H_HH_neg_Tree.tree_lo_4
      Shards.M2D_H_HH_neg_Tree.hroot_lo_4 Shards.M2D_H_HH_neg_Tree.hbatches_lo_4
      Shards.M2D_H_HH_neg_Tree.htree_lo_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_HH_neg_5 root2_H_HH_neg
      Shards.M2D_H_HH_neg_Tree.batches_lo_5 Shards.M2D_H_HH_neg_Tree.tree_lo_5
      Shards.M2D_H_HH_neg_Tree.hroot_lo_5 Shards.M2D_H_HH_neg_Tree.hbatches_lo_5
      Shards.M2D_H_HH_neg_Tree.htree_lo_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_H_HH_neg_6 root2_H_HH_neg
      Shards.M2D_H_HH_neg_Tree.batches_lo_6 Shards.M2D_H_HH_neg_Tree.tree_lo_6
      Shards.M2D_H_HH_neg_Tree.hroot_lo_6 Shards.M2D_H_HH_neg_Tree.hbatches_lo_6
      Shards.M2D_H_HH_neg_Tree.htree_lo_6 y1 y4 h1l h1h h4l h4h

private theorem m2d_H_HH_neg_hi : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_H_HH_neg.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_H_HH_neg.hi 0) : ℝ) →
    (qrToQ (root2_H_HH_neg.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_H_HH_neg.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pHi_H_HH_neg k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨true, false, false, cdHi_H_HH_neg, w.1, w.2.1, w.2.2.1, w.2.2.2,
        pHi_H_HH_neg k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_HH_neg_0 root2_H_HH_neg
      Shards.M2D_H_HH_neg_Tree.batches_hi_0 Shards.M2D_H_HH_neg_Tree.tree_hi_0
      Shards.M2D_H_HH_neg_Tree.hroot_hi_0 Shards.M2D_H_HH_neg_Tree.hbatches_hi_0
      Shards.M2D_H_HH_neg_Tree.htree_hi_0 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_HH_neg_1 root2_H_HH_neg
      Shards.M2D_H_HH_neg_Tree.batches_hi_1 Shards.M2D_H_HH_neg_Tree.tree_hi_1
      Shards.M2D_H_HH_neg_Tree.hroot_hi_1 Shards.M2D_H_HH_neg_Tree.hbatches_hi_1
      Shards.M2D_H_HH_neg_Tree.htree_hi_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_HH_neg_2 root2_H_HH_neg
      Shards.M2D_H_HH_neg_Tree.batches_hi_2 Shards.M2D_H_HH_neg_Tree.tree_hi_2
      Shards.M2D_H_HH_neg_Tree.hroot_hi_2 Shards.M2D_H_HH_neg_Tree.hbatches_hi_2
      Shards.M2D_H_HH_neg_Tree.htree_hi_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_HH_neg_3 root2_H_HH_neg
      Shards.M2D_H_HH_neg_Tree.batches_hi_3 Shards.M2D_H_HH_neg_Tree.tree_hi_3
      Shards.M2D_H_HH_neg_Tree.hroot_hi_3 Shards.M2D_H_HH_neg_Tree.hbatches_hi_3
      Shards.M2D_H_HH_neg_Tree.htree_hi_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_HH_neg_4 root2_H_HH_neg
      Shards.M2D_H_HH_neg_Tree.batches_hi_4 Shards.M2D_H_HH_neg_Tree.tree_hi_4
      Shards.M2D_H_HH_neg_Tree.hroot_hi_4 Shards.M2D_H_HH_neg_Tree.hbatches_hi_4
      Shards.M2D_H_HH_neg_Tree.htree_hi_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_HH_neg_5 root2_H_HH_neg
      Shards.M2D_H_HH_neg_Tree.batches_hi_5 Shards.M2D_H_HH_neg_Tree.tree_hi_5
      Shards.M2D_H_HH_neg_Tree.hroot_hi_5 Shards.M2D_H_HH_neg_Tree.hbatches_hi_5
      Shards.M2D_H_HH_neg_Tree.htree_hi_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_H_HH_neg_6 root2_H_HH_neg
      Shards.M2D_H_HH_neg_Tree.batches_hi_6 Shards.M2D_H_HH_neg_Tree.tree_hi_6
      Shards.M2D_H_HH_neg_Tree.hroot_hi_6 Shards.M2D_H_HH_neg_Tree.hbatches_hi_6
      Shards.M2D_H_HH_neg_Tree.htree_hi_6 y1 y4 h1l h1h h4l h4h

/-- **Master Theorem M3a (`H_LH_neg`)**: covers `nliOx3q1h_n1_i3` (`y1 ≤ 2·h0 ≤ y4`, `B < 0`). -/
theorem master_H_LH_neg {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLo_H_LH_neg cdHi_H_LH_neg pLo_H_LH_neg pHi_H_LH_neg true cB cA cBb
      cC a1 b1 a4 b4 = true)
    (hsub1 : (qrToQ (root2_H_LH_neg.lo 0) : ℝ) ≤ (qrToQ a1 : ℝ) ∧ (qrToQ b1 : ℝ) ≤ (qrToQ
      (root2_H_LH_neg.hi 0) : ℝ))
    (hsub4 : (qrToQ (root2_H_LH_neg.lo 1) : ℝ) ≤ (qrToQ a4 : ℝ) ∧ (qrToQ b4 : ℝ) ≤ (qrToQ
      (root2_H_LH_neg.hi 1) : ℝ))
    {x : Fin 6 → ℝ}
    (hx0 : (qrToQ a1 : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ b1 : ℝ))
    (hx1 : (qrToQ wLoQR : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ wHiQR : ℝ))
    (hx2 : (qrToQ wLoQR : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ wHiQR : ℝ))
    (hx3 : (qrToQ a4 : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ b4 : ℝ))
    (hx4 : (qrToQ wLoQR : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ wHiQR : ℝ))
    (hx5 : (qrToQ wLoQR : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ wHiQR : ℝ)) :
    0 < oxGenFCfg ⟨true, true, vec6 true true true false true true, cB, cA, cBb, cC⟩ x :=
  master_d2_regime_close true true false root_H_LH_neg_d2_lo root2_H_LH_neg
    cdLo_H_LH_neg cdHi_H_LH_neg pLo_H_LH_neg pHi_H_LH_neg cfg_H_LH_neg_d2_lo cfg_H_LH_neg_d2_hi
    (rootB_of_d2 rfl
      Kepler.Nli.OxCompact.Masters.Shards.Wing_H_LH_neg_d2_Tree.hrootB_H_LH_neg_d2_lo)
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    (by dsimp [cfg_H_LH_neg_d2_lo, cdLo_H_LH_neg]; simp only [qrToQ_eq_div]; norm_num)
    (by dsimp [cfg_H_LH_neg_d2_hi, cdHi_H_LH_neg]; simp only [qrToQ_eq_div]; norm_num)
    ⟨rfl, rfl,
      by
        dsimp [root_H_LH_neg_d2_lo, root2_H_LH_neg, vec6, vec2]
        simp only [qrToQ_eq_div]
        norm_num,
      by
        dsimp [root_H_LH_neg_d2_lo, root2_H_LH_neg, vec6, vec2]
        simp only [qrToQ_eq_div]
        norm_num⟩
    d2_H_LH_neg_lo d2_H_LH_neg_hi m2d_H_LH_neg_lo m2d_H_LH_neg_hi
    hbern hsub1 hsub4 hx0 hx1 hx2 hx3 hx4 hx5

/-- **Master Theorem M3b (`H_HH_neg`)**: covers all 17 half-quarter slices with `y1, y4 ≥ 2·h0`, `B
< 0`. -/
theorem master_H_HH_neg {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLo_H_HH_neg cdHi_H_HH_neg pLo_H_HH_neg pHi_H_HH_neg true cB cA cBb
      cC a1 b1 a4 b4 = true)
    (hsub1 : (qrToQ (root2_H_HH_neg.lo 0) : ℝ) ≤ (qrToQ a1 : ℝ) ∧ (qrToQ b1 : ℝ) ≤ (qrToQ
      (root2_H_HH_neg.hi 0) : ℝ))
    (hsub4 : (qrToQ (root2_H_HH_neg.lo 1) : ℝ) ≤ (qrToQ a4 : ℝ) ∧ (qrToQ b4 : ℝ) ≤ (qrToQ
      (root2_H_HH_neg.hi 1) : ℝ))
    {x : Fin 6 → ℝ}
    (hx0 : (qrToQ a1 : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ b1 : ℝ))
    (hx1 : (qrToQ wLoQR : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ wHiQR : ℝ))
    (hx2 : (qrToQ wLoQR : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ wHiQR : ℝ))
    (hx3 : (qrToQ a4 : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ b4 : ℝ))
    (hx4 : (qrToQ wLoQR : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ wHiQR : ℝ))
    (hx5 : (qrToQ wLoQR : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ wHiQR : ℝ)) :
    0 < oxGenFCfg ⟨true, true, vec6 false true true false true true, cB, cA, cBb, cC⟩ x :=
  master_d2_regime_close true false false root_H_HH_neg_d2_lo root2_H_HH_neg
    cdLo_H_HH_neg cdHi_H_HH_neg pLo_H_HH_neg pHi_H_HH_neg cfg_H_HH_neg_d2_lo cfg_H_HH_neg_d2_hi
    (rootB_of_d2 rfl
      Kepler.Nli.OxCompact.Masters.Shards.Wing_H_HH_neg_d2_Tree.hrootB_H_HH_neg_d2_lo)
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    (by dsimp [cfg_H_HH_neg_d2_lo, cdLo_H_HH_neg]; simp only [qrToQ_eq_div]; norm_num)
    (by dsimp [cfg_H_HH_neg_d2_hi, cdHi_H_HH_neg]; simp only [qrToQ_eq_div]; norm_num)
    ⟨rfl, rfl,
      by
        dsimp [root_H_HH_neg_d2_lo, root2_H_HH_neg, vec6, vec2]
        simp only [qrToQ_eq_div]
        norm_num,
      by
        dsimp [root_H_HH_neg_d2_lo, root2_H_HH_neg, vec6, vec2]
        simp only [qrToQ_eq_div]
        norm_num⟩
    d2_H_HH_neg_lo d2_H_HH_neg_hi m2d_H_HH_neg_lo m2d_H_HH_neg_hi
    hbern hsub1 hsub4 hx0 hx1 hx2 hx3 hx4 hx5

end Kepler.Nli.OxCompact.Masters
