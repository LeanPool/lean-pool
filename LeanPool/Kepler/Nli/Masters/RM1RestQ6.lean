/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.MasterM1
public import LeanPool.Kepler.Nli.Masters.Shards.RM1M2DTree
public import LeanPool.Kepler.Nli.Banks.Rest.NliBanks17
public import LeanPool.Kepler.Text.Packing.PA21.Tsk034Capstone

/-!
# RM1Rest Q6

Kepler.Nli.Masters.RM1_RestQ6 — Master RM1 (Joint Pilot-1 `M1` Reuse Absorbing ALL 6 `M × S⁵` Rest
Debts).

Reuses Pilot 1's compiled wing-concavity theorems (`d2_QH_L_{lo,hi}`, `d2_QH_H_{lo,hi}`) and
non-`c0` corner shards (`M2D_Q_L_*`, `M2D_Q_H_*`) verbatim, updating ONLY `c0_0000.hi` with the
joint polynomial (100% compatible with all 138/138 `OXLZLEZ Q` slices) + 25 2D `PJet 2` leaves
for `QITNPEA3848804089`'s `c0_0000` corner.

Proves all 6 verbatim `Nli.lean` theorem statements:
  1. `bank_QITNPEA5814748276`
  2. `bank_BIXPCGW9455898160`
  3. `bank_QITNPEA6206775865`
  4. `bank_QITNPEA5653753305`
  5. `bank_ZTGIJCF4_0_0_0_0`
  6. `bank_QITNPEA3848804089`

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/

@[expose] public section


namespace Kepler.Nli.Masters.RM1_RestQ6

open OxI Kepler.Geom Kepler.Text Kepler.Text.Fan
open Kepler.Nli.Engines.OxCompact Kepler.Nli.OxCompact.Masters
open Kepler.Nli.OxCompact.Masters.Shards.WingCfg
open Kepler.Nli.OxCompact.Masters.Shards.M2DCfg
open Kepler.Nli.Masters.Shards.RM1_Cfg
open Kepler.Nli.Masters.Shards.RM1_Lo_Cfg
open Kepler.Nli.Masters.Shards.RM1_Bern

/-! ## 1. Joint 7-corner `PJet 2` proofs reusing Pilot 1's compiled shards -/

private theorem m2d_Q_L_lo_reuse : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_Q_L.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_Q_L.hi 0) : ℝ) →
    (qrToQ (root2_Q_L.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_Q_L.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pLo_RM1_Q_L k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨false, true, true, cdLo_Q_L, w.1, w.2.1, w.2.2.1, w.2.2.2, pLo_RM1_Q_L
        k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_RM1_Q_L_0 root2_Q_L
      Kepler.Nli.Masters.Shards.RM1_M2D_Lo_Tree.batches_QL_c0_lo
      Kepler.Nli.Masters.Shards.RM1_M2D_Lo_Tree.tree_QL_c0_lo
      Kepler.Nli.Masters.Shards.RM1_M2D_Lo_Tree.hroot_QL_c0_lo
      Kepler.Nli.Masters.Shards.RM1_M2D_Lo_Tree.hbatches_QL_c0_lo
      Kepler.Nli.Masters.Shards.RM1_M2D_Lo_Tree.htree_QL_c0_lo y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_L_1 root2_Q_L
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_lo_1
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_lo_1
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_lo_1
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hbatches_lo_1
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_lo_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_L_2 root2_Q_L
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_lo_2
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_lo_2
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_lo_2
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hbatches_lo_2
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_lo_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_L_3 root2_Q_L
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_lo_3
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_lo_3
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_lo_3
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hbatches_lo_3
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_lo_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_L_4 root2_Q_L
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_lo_4
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_lo_4
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_lo_4
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hbatches_lo_4
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_lo_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_L_5 root2_Q_L
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_lo_5
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_lo_5
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_lo_5
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hbatches_lo_5
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_lo_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_L_6 root2_Q_L
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_lo_6
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_lo_6
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_lo_6
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hbatches_lo_6
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_lo_6 y1 y4 h1l h1h h4l h4h

private theorem m2d_RM1_Q_L_hi : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_Q_L.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_Q_L.hi 0) : ℝ) →
    (qrToQ (root2_Q_L.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_Q_L.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pHi_RM1_Q_L k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨false, true, true, cdHi_Q_L, w.1, w.2.1, w.2.2.1, w.2.2.2, pHi_RM1_Q_L
        k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_RM1_Q_L_0 root2_Q_L
      Kepler.Nli.Masters.Shards.RM1_M2D_Tree.batches_QL_c0_hi
      Kepler.Nli.Masters.Shards.RM1_M2D_Tree.tree_QL_c0_hi
      Kepler.Nli.Masters.Shards.RM1_M2D_Tree.hroot_QL_c0_hi
      Kepler.Nli.Masters.Shards.RM1_M2D_Tree.hbatches_QL_c0_hi
      Kepler.Nli.Masters.Shards.RM1_M2D_Tree.htree_QL_c0_hi y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_L_1 root2_Q_L
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_hi_1
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_hi_1
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_hi_1
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hbatches_hi_1
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_hi_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_L_2 root2_Q_L
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_hi_2
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_hi_2
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_hi_2
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hbatches_hi_2
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_hi_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_L_3 root2_Q_L
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_hi_3
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_hi_3
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_hi_3
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hbatches_hi_3
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_hi_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_L_4 root2_Q_L
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_hi_4
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_hi_4
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_hi_4
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hbatches_hi_4
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_hi_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_L_5 root2_Q_L
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_hi_5
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_hi_5
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_hi_5
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hbatches_hi_5
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_hi_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_L_6 root2_Q_L
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_hi_6
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_hi_6
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hroot_hi_6
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.hbatches_hi_6
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.htree_hi_6 y1 y4 h1l h1h h4l h4h

private theorem m2d_Q_H_lo_reuse : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_Q_H.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_Q_H.hi 0) : ℝ) →
    (qrToQ (root2_Q_H.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_Q_H.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pLo_RM1_Q_H k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨false, false, true, cdLo_Q_H, w.1, w.2.1, w.2.2.1, w.2.2.2,
        pLo_RM1_Q_H k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_RM1_Q_H_0 root2_Q_H
      Kepler.Nli.Masters.Shards.RM1_M2D_Lo_Tree.batches_QH_c0_lo
      Kepler.Nli.Masters.Shards.RM1_M2D_Lo_Tree.tree_QH_c0_lo
      Kepler.Nli.Masters.Shards.RM1_M2D_Lo_Tree.hroot_QH_c0_lo
      Kepler.Nli.Masters.Shards.RM1_M2D_Lo_Tree.hbatches_QH_c0_lo
      Kepler.Nli.Masters.Shards.RM1_M2D_Lo_Tree.htree_QH_c0_lo y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_H_1 root2_Q_H
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_lo_1
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_lo_1
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_lo_1
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hbatches_lo_1
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_lo_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_H_2 root2_Q_H
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_lo_2
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_lo_2
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_lo_2
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hbatches_lo_2
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_lo_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_H_3 root2_Q_H
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_lo_3
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_lo_3
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_lo_3
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hbatches_lo_3
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_lo_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_H_4 root2_Q_H
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_lo_4
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_lo_4
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_lo_4
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hbatches_lo_4
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_lo_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_H_5 root2_Q_H
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_lo_5
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_lo_5
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_lo_5
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hbatches_lo_5
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_lo_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgLo_Q_H_6 root2_Q_H
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_lo_6
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_lo_6
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_lo_6
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hbatches_lo_6
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_lo_6 y1 y4 h1l h1h h4l h4h

private theorem m2d_RM1_Q_H_hi : ∀ (k : Fin 7) (y1 y4 : ℝ),
    (qrToQ (root2_Q_H.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2_Q_H.hi 0) : ℝ) →
    (qrToQ (root2_Q_H.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2_Q_H.hi 1) : ℝ) →
    let w := cornerWingsQR k
    evalPoly2D (pHi_RM1_Q_H k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨false, false, true, cdHi_Q_H, w.1, w.2.1, w.2.2.1, w.2.2.2,
        pHi_RM1_Q_H k⟩) (cornerVec6 k y1 y4) := by
  intro k y1 y4 h1l h1h h4l h4h
  fin_cases k
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_RM1_Q_H_0 root2_Q_H
      Kepler.Nli.Masters.Shards.RM1_M2D_Tree.batches_QH_c0_hi
      Kepler.Nli.Masters.Shards.RM1_M2D_Tree.tree_QH_c0_hi
      Kepler.Nli.Masters.Shards.RM1_M2D_Tree.hroot_QH_c0_hi
      Kepler.Nli.Masters.Shards.RM1_M2D_Tree.hbatches_QH_c0_hi
      Kepler.Nli.Masters.Shards.RM1_M2D_Tree.htree_QH_c0_hi y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_H_1 root2_Q_H
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_hi_1
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_hi_1
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_hi_1
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hbatches_hi_1
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_hi_1 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_H_2 root2_Q_H
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_hi_2
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_hi_2
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_hi_2
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hbatches_hi_2
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_hi_2 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_H_3 root2_Q_H
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_hi_3
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_hi_3
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_hi_3
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hbatches_hi_3
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_hi_3 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_H_4 root2_Q_H
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_hi_4
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_hi_4
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_hi_4
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hbatches_hi_4
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_hi_4 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_H_5 root2_Q_H
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_hi_5
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_hi_5
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_hi_5
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hbatches_hi_5
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_hi_5 y1 y4 h1l h1h h4l h4h
  · exact oxCorner2D_gt_poly_analytic56 cfgHi_Q_H_6 root2_Q_H
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.batches_hi_6
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.tree_hi_6
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hroot_hi_6
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.hbatches_hi_6
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_Tree.htree_hi_6 y1 y4 h1l h1h h4l h4h

/-! ## 2. Parametric RM1 Master Theorems (`Q_L` & `Q_H`) -/

private theorem rootB_of_d2 {cfg1 cfg2 : OxDebtCfg} {root : CBox6}
    (hlm : cfg1.lmMask = cfg2.lmMask)
    (h : checkD2WingRootB cfg2 root = true) : checkDerivRootB cfg1 root = true := by
  rw [checkDerivRootB_congr_lmMask hlm, ← checkDerivRootCoreB_eq]
  unfold checkD2WingRootB at h
  exact ((Bool.and_eq_true _ _).mp h).2

theorem master_RM1_Q_L {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLo_Q_L cdHi_Q_L pLo_RM1_Q_L pHi_RM1_Q_L false cB cA cBb cC a1 b1
      a4 b4 = true)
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
    cdLo_Q_L cdHi_Q_L pLo_RM1_Q_L pHi_RM1_Q_L cfg_QH_L_merged_d2_lo cfg_QH_L_merged_d2_hi
    (rootB_of_d2 rfl Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_lo_Tree.hrootB)
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    (by dsimp [cfg_QH_L_merged_d2_lo, cdLo_Q_L]; simp only [qrToQ_eq_div]; norm_num)
    (by dsimp [cfg_QH_L_merged_d2_hi, cdHi_Q_L]; simp only [qrToQ_eq_div]; norm_num)
    ⟨rfl, rfl,
      by dsimp [root_QH_L_merged_d2_lo, root2_Q_L, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num,
      by dsimp [root_QH_L_merged_d2_lo, root2_Q_L, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num⟩
    d2_QH_L_lo d2_QH_L_hi m2d_Q_L_lo_reuse m2d_RM1_Q_L_hi
    hbern hsub1 hsub4 hx0 hx1 hx2 hx3 hx4 hx5

theorem master_RM1_Q_H {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLo_Q_H cdHi_Q_H pLo_RM1_Q_H pHi_RM1_Q_H false cB cA cBb cC a1 b1
      a4 b4 = true)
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
    cdLo_Q_H cdHi_Q_H pLo_RM1_Q_H pHi_RM1_Q_H cfg_QH_H_merged_d2_lo cfg_QH_H_merged_d2_hi
    (rootB_of_d2 rfl Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_Tree.hrootB)
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    (by dsimp [cfg_QH_H_merged_d2_lo, cdLo_Q_H]; simp only [qrToQ_eq_div]; norm_num)
    (by dsimp [cfg_QH_H_merged_d2_hi, cdHi_Q_H]; simp only [qrToQ_eq_div]; norm_num)
    ⟨rfl, rfl,
      by dsimp [root_QH_H_merged_d2_lo, root2_Q_H, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num,
      by dsimp [root_QH_H_merged_d2_lo, root2_Q_H, vec6, vec2]; simp only [qrToQ_eq_div]; norm_num⟩
    d2_QH_H_lo d2_QH_H_hi m2d_Q_H_lo_reuse m2d_RM1_Q_H_hi
    hbern hsub1 hsub4 hx0 hx1 hx2 hx3 hx4 hx5

/-! ## 3. Shared `M × S⁵` bridge helper for `gamma4 + rB * dihY + rC > 0` -/

private theorem rm1_wing_mem {y : ℝ} (hl : (2 : ℝ) ≤ y) (hh : y ≤ 2 * hminus) :
    (qrToQ wLoQR : ℝ) ≤ y ∧ y ≤ (qrToQ wHiQR : ℝ) := by
  have hmn := Kepler.NliBanks17.nb17_two_hminus_bounds
  dsimp [wLoQR, wHiQR]; simp only [qrToQ_eq_div]; constructor <;> linarith [hmn.2]

private theorem rm1_close_Q_box (cB cC : QR) (rB rC : ℝ)
    (hB : (qrToQ cB : ℝ) = rB) (hC : (qrToQ cC : ℝ) = rC)
    (hbernL : checkSlice7Corners cdLo_Q_L cdHi_Q_L pLo_RM1_Q_L pHi_RM1_Q_L false cB dZero dZero cC
      ⟨4927, 1999⟩ ⟨63, 24⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ = true)
    (hbernH : checkSlice7Corners cdLo_Q_H cdHi_Q_H pLo_RM1_Q_H pHi_RM1_Q_H false cB dZero dZero cC
      ⟨63, 24⟩ ⟨6627, 2499⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ = true)
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + rB * dihY y1 y2 y3 y4 y5 y6 + rC > 0 := by
  have hmn := Kepler.NliBanks17.nb17_two_hminus_bounds
  have hp : hplus = (1.3254 : ℝ) := rfl
  have hx1_w := rm1_wing_mem h2l h2h
  have hx2_w := rm1_wing_mem h3l h3h
  have hx3_w := rm1_wing_mem h4l h4h
  have hx4_w := rm1_wing_mem h5l h5h
  have hx5_w := rm1_wing_mem h6l h6h
  have hpos : ∀ lm1 : Bool,
      0 < oxGenFCfg ⟨false, false, vec6 lm1 true true true true true, cB, dZero, dZero, cC⟩ (vec6 y1
        y2 y3 y4 y5 y6) →
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + rB * dihY y1 y2 y3 y4 y5 y6 + rC > 0 := by
    intro lm1 h
    have hB' : ((((cB.n : ℚ) / ((cB.d : ℚ) + 1) : ℚ) : ℝ)) = rB := hB
    have hC' : ((((cC.n : ℚ) / ((cC.d : ℚ) + 1) : ℚ) : ℝ)) = rC := hC
    unfold oxGenFCfg oxGenF at h
    simp only [vec6, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, add_zero, dZero,
      Int.cast_zero, Nat.cast_zero, zero_add, zero_div, Rat.cast_zero, hB', hC'] at h
    exact h
  by_cases hy1 : y1 ≤ (2.52 : ℝ)
  · refine hpos true (master_RM1_Q_L hbernL
      (by dsimp [root2_Q_L, vec2]; simp only [qrToQ_eq_div]; constructor <;> norm_num)
      (by dsimp [root2_Q_L, vec2]; simp only [qrToQ_eq_div]; constructor <;> norm_num)
      (by simp only [vec6, qrToQ_eq_div]; constructor <;> linarith [hmn.1])
      hx1_w hx2_w (by simpa [vec6, wLoQR, wHiQR] using hx3_w) hx4_w hx5_w)
  · refine hpos false (master_RM1_Q_H hbernH
      (by dsimp [root2_Q_H, vec2]; simp only [qrToQ_eq_div]; constructor <;> norm_num)
      (by dsimp [root2_Q_H, vec2]; simp only [qrToQ_eq_div]; constructor <;> norm_num)
      (by simp only [vec6, qrToQ_eq_div]; constructor <;> linarith [hp])
      hx1_w hx2_w (by simpa [vec6, wLoQR, wHiQR] using hx3_w) hx4_w hx5_w)

/-! ## 4. Soundness of `checkSliceNon0Corners` (for #6 `QITNPEA3848804089`) -/

private theorem checkSliceNon0Corners_sound {cdLo cdHi : QR} {pLo pHi : Fin 7 → Poly2D}
    {hasBump : Bool} {cB cA cBb cC a1 b1 a4 b4 : QR}
    (h : checkSliceNon0Corners cdLo cdHi pLo pHi hasBump cB cA cBb cC a1 b1 a4 b4 = true) :
    (qrToQ cdLo : ℝ) ≤ (qrToQ cB : ℝ) ∧ (qrToQ cB : ℝ) ≤ (qrToQ cdHi : ℝ) ∧
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (qrToQ cB : ℝ) = (1 - t) * (qrToQ cdLo : ℝ) + t * (qrToQ cdHi : ℝ) ∧
      ∀ k : Fin 7, k ≠ 0 → ∀ y1 y4 : ℝ,
        (qrToQ a1 : ℝ) ≤ y1 → y1 ≤ (qrToQ b1 : ℝ) →
        (qrToQ a4 : ℝ) ≤ y4 → y4 ≤ (qrToQ b4 : ℝ) →
        0 < (1 - t) * evalPoly2D (pLo k) y1 y4 + t * evalPoly2D (pHi k) y1 y4
          + (if hasBump then bump (y1 / 2) - bump (y4 / 2) else 0)
          + (qrToQ cA : ℝ) * y1
          + (qrToQ cBb : ℝ) * ((qrToQ (cornerWingsQR k).1 : ℝ) + (qrToQ (cornerWingsQR k).2.1 : ℝ)
              + (qrToQ (cornerWingsQR k).2.2.1 : ℝ) + (qrToQ (cornerWingsQR k).2.2.2 : ℝ))
          + (qrToQ cC : ℝ) := by
  unfold checkSliceNon0Corners at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hloB, hhiB⟩, hall⟩ := h
  have hqr : ∀ q : QR, (qrVal q : ℝ) = (qrToQ q : ℝ) := fun _ => rfl
  have hlo : (qrToQ cdLo : ℝ) ≤ (qrToQ cB : ℝ) := by
    simpa [RatQ.ofQR_toR, hqr] using RatQ.leB_sound hloB
  have hhi : (qrToQ cB : ℝ) ≤ (qrToQ cdHi : ℝ) := by
    simpa [RatQ.ofQR_toR, hqr] using RatQ.leB_sound hhiB
  set tQ : RatQ := if (RatQ.ofQR cdLo).eqB (RatQ.ofQR cdHi) then RatQ.zero
    else RatQ.div (RatQ.sub (RatQ.ofQR cB) (RatQ.ofQR cdLo)) (RatQ.sub (RatQ.ofQR cdHi) (RatQ.ofQR
      cdLo))
  have ht_props : 0 ≤ tQ.toR ∧ tQ.toR ≤ 1 ∧
      (qrToQ cB : ℝ) = (1 - tQ.toR) * (qrToQ cdLo : ℝ) + tQ.toR * (qrToQ cdHi : ℝ) := by
    by_cases heq : (RatQ.ofQR cdLo).eqB (RatQ.ofQR cdHi) = true
    · have hEqR : (qrToQ cdLo : ℝ) = (qrToQ cdHi : ℝ) := by
        simpa [RatQ.ofQR_toR, hqr] using RatQ.eqB_sound heq
      have ht0 : tQ.toR = 0 := by dsimp [tQ]; simp only [heq, ↓reduceIte]; exact RatQ.zero_toR
      rw [ht0]; refine ⟨le_rfl, by norm_num, by linarith⟩
    · have hneB : (RatQ.ofQR cdLo).eqB (RatQ.ofQR cdHi) = false := Bool.eq_false_iff.mpr heq
      have hneR : (qrToQ cdLo : ℝ) ≠ (qrToQ cdHi : ℝ) := by
        simpa [RatQ.ofQR_toR, hqr] using RatQ.ne_of_eqB_false hneB
      have hden_pos : 0 < (qrToQ cdHi : ℝ) - (qrToQ cdLo : ℝ) :=
        lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr (Ne.symm hneR)))
      have ht_eq : tQ.toR = ((qrToQ cB : ℝ) - (qrToQ cdLo : ℝ)) / ((qrToQ cdHi : ℝ) - (qrToQ cdLo :
        ℝ)) := by
        dsimp [tQ]; simp only [heq, Bool.false_eq_true, ↓reduceIte]
        rw [RatQ.div_toR _ _ (by
          rw [RatQ.sub_toR, RatQ.ofQR_toR, RatQ.ofQR_toR, hqr, hqr]
          linarith)]
        rw [RatQ.sub_toR, RatQ.sub_toR, RatQ.ofQR_toR, RatQ.ofQR_toR, RatQ.ofQR_toR, hqr, hqr, hqr]
      rw [ht_eq]
      refine ⟨div_nonneg (by linarith) (le_of_lt hden_pos),
        (div_le_one hden_pos).mpr (by linarith), ?_⟩
      field_simp [ne_of_gt hden_pos]; ring
  refine ⟨hlo, hhi, tQ.toR, ht_props.1, ht_props.2.1, ht_props.2.2, ?_⟩
  intro k hk0 y1 y4 hy1l hy1h hy4l hy4h
  have hk_mem : k ∈ ([⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by
    decide⟩, ⟨6, by decide⟩] : List (Fin 7)) := by
    fin_cases k <;> first | exact absurd rfl hk0 | decide
  have hk := hall k hk_mem
  obtain ⟨⟨hm1, hm4⟩, hbern⟩ := hk
  have hm1R : (RPoly2D.ofPoly2D (pLo k)).m1.toR = (RPoly2D.ofPoly2D (pHi k)).m1.toR :=
    RatQ.eqB_sound hm1
  have hm4R : (RPoly2D.ofPoly2D (pLo k)).m4.toR = (RPoly2D.ofPoly2D (pHi k)).m4.toR :=
    RatQ.eqB_sound hm4
  have hpos := checkRPoly2DBern_sound hbern
    (by simpa [RatQ.ofQR_toR, hqr] using hy1l) (by simpa [RatQ.ofQR_toR, hqr] using hy1h)
    (by simpa [RatQ.ofQR_toR, hqr] using hy4l) (by simpa [RatQ.ofQR_toR, hqr] using hy4h)
  rw [evalRPoly2D_addSliceTerms, evalRPoly2D_comb _ _ _ hm1R hm4R,
      evalRPoly2D_ofPoly2D, evalRPoly2D_ofPoly2D,
      RatQ.ofQR_toR, RatQ.ofQR_toR, RatQ.ofQR_toR, cornerWSum_toR] at hpos
  simp only [hqr] at hpos
  linarith

/-! ## 5. All 6 Verbatim `Nli.lean` Theorems (`RM1`) -/

/-- RM1 #2: verbatim `nliRestBIXPCGW9455898160 : bank_BIXPCGW9455898160`. -/
theorem nliRestBIXPCGW9455898160_proved : bank_BIXPCGW9455898160 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have h := rm1_close_Q_box dZero ⟨569, 99999⟩ 0 0.00569
    qrToQ_dZero (by rw [qrToQ_eq_div]; norm_num)
    bern_BIX9455898160_QL bern_BIX9455898160_QH h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  linarith

/-- RM1 #3: verbatim `nliRestQITNPEA6206775865 : bank_QITNPEA6206775865`. -/
theorem nliRestQITNPEA6206775865_proved : bank_QITNPEA6206775865 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have h := rm1_close_Q_box ⟨(-609451 : Int), 99999999⟩ ⟨142852, 9999999⟩
    (-0.00609451) 0.0142852
    (by rw [qrToQ_eq_div]; norm_num) (by rw [qrToQ_eq_div]; norm_num)
    bern_6206775865_QL bern_6206775865_QH h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  linarith

/-- RM1 #4: verbatim `nliRestQITNPEA5653753305 : bank_QITNPEA5653753305`. -/
theorem nliRestQITNPEA5653753305_proved : bank_QITNPEA5653753305 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have h := rm1_close_Q_box ⟨(-42 : Int), 999⟩ ⟨659, 9999⟩
    (-0.042) 0.0659
    (by rw [qrToQ_eq_div]; norm_num) (by rw [qrToQ_eq_div]; norm_num)
    bern_5653753305_QL bern_5653753305_QH h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  linarith

/-- RM1 #5: verbatim `nliRestZTGIJCF4_0_0_0_0 : bank_ZTGIJCF4_0_0_0_0`. -/
theorem nliRestZTGIJCF4_0_0_0_0_proved : bank_ZTGIJCF4_0_0_0_0 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have h3l' : 2 ≤ y3 := by simpa [bank_ZTGIJCF4lo] using h3l
  have h3h' : y3 ≤ 2 * hminus := by simpa [bank_ZTGIJCF4hi] using h3h
  have h4l' : 2 ≤ y4 := by simpa [bank_ZTGIJCF4lo] using h4l
  have h4h' : y4 ≤ 2 * hminus := by simpa [bank_ZTGIJCF4hi] using h4h
  have h5l' : 2 ≤ y5 := by simpa [bank_ZTGIJCF4lo] using h5l
  have h5h' : y5 ≤ 2 * hminus := by simpa [bank_ZTGIJCF4hi] using h5h
  have h6l' : 2 ≤ y6 := by simpa [bank_ZTGIJCF4lo] using h6l
  have h6h' : y6 ≤ 2 * hminus := by simpa [bank_ZTGIJCF4hi] using h6h
  left
  have h := rm1_close_Q_box ⟨445813, 9999999⟩ ⟨(-560305 : Int), 9999999⟩
    0.0445813 (-0.0560305)
    (by rw [qrToQ_eq_div]; norm_num) (by rw [qrToQ_eq_div]; norm_num)
    bern_ZTGIJCF4_0000_QL bern_ZTGIJCF4_0000_QH h1l h1h h2l h2h h3l' h3h' h4l' h4h' h5l' h5h' h6l'
      h6h'
  norm_num [bankGenMid, aSpine5, bSpine5]
  linarith

private def cB38 : QR := ⟨59741, 499999⟩
private def cC38 : QR := ⟨(-161517 : Int), 999999⟩

private theorem rm1_3848_hB : (qrToQ cB38 : ℝ) = 0.119482 := by
  dsimp [cB38]; rw [qrToQ_eq_div]; norm_num

private theorem rm1_3848_hC : (qrToQ cC38 : ℝ) = -0.161517 := by
  dsimp [cC38]; rw [qrToQ_eq_div]; norm_num

private theorem rm1_3848_fin (y1 y2 y3 y4 y5 y6 : ℝ) (lm1 : Bool)
    (h : 0 < oxGenFCfg ⟨false, false, vec6 lm1 true true true true true, cB38, dZero, dZero, cC38⟩
      (vec6 y1 y2 y3 y4 y5 y6)) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun - 0.161517 + 0.119482 * dihY y1 y2 y3 y4 y5 y6 > 0 := by
  have hB38' : ((((cB38.n : ℚ) / ((cB38.d : ℚ) + 1) : ℚ) : ℝ)) = 0.119482 := rm1_3848_hB
  have hC38' : ((((cC38.n : ℚ) / ((cC38.d : ℚ) + 1) : ℚ) : ℝ)) = -0.161517 := rm1_3848_hC
  unfold oxGenFCfg oxGenF at h
  simp only [vec6, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, add_zero, dZero,
    Int.cast_zero, Nat.cast_zero, zero_add, zero_div, Rat.cast_zero, hB38', hC38'] at h
  linarith

private theorem rm1_3848_non0_pt
    (lm1 : Bool) (cdLo cdHi : QR) (pLo pHi : Fin 7 → Poly2D)
    (k : Fin 7) (y1 y4 t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hB_eq : (qrToQ cB38 : ℝ) = (1 - t) * (qrToQ cdLo : ℝ) + t * (qrToQ cdHi : ℝ))
    (hb : 0 < (1 - t) * evalPoly2D (pLo k) y1 y4 + t * evalPoly2D (pHi k) y1 y4 + (qrToQ cC38 : ℝ))
    (h1 : evalPoly2D (pLo k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨false, lm1, true, cdLo, (cornerWingsQR k).1, (cornerWingsQR k).2.1,
        (cornerWingsQR k).2.2.1, (cornerWingsQR k).2.2.2, pLo k⟩) (cornerVec6 k y1 y4))
    (h2 : evalPoly2D (pHi k) y1 y4 <
      oxGenFCfg (cornerOxCfg ⟨false, lm1, true, cdHi, (cornerWingsQR k).1, (cornerWingsQR k).2.1,
        (cornerWingsQR k).2.2.1, (cornerWingsQR k).2.2.2, pHi k⟩) (cornerVec6 k y1 y4)) :
    0 < oxGenFCfg ⟨false, false, vec6 lm1 true true true true true, cB38, dZero, dZero, cC38⟩
      (cornerVec6 k y1 y4) := by
  have hlin : oxGenFCfg ⟨false, false, vec6 lm1 true true true true true, cB38, dZero, dZero, cC38⟩
      (cornerVec6 k y1 y4) =
      (1 - t) * oxGenFCfg (cornerOxCfg ⟨false, lm1, true, cdLo, (cornerWingsQR k).1, (cornerWingsQR
          k).2.1,
        (cornerWingsQR k).2.2.1, (cornerWingsQR k).2.2.2, pLo k⟩) (cornerVec6 k y1 y4)
      + t * oxGenFCfg (cornerOxCfg ⟨false, lm1, true, cdHi, (cornerWingsQR k).1, (cornerWingsQR
        k).2.1,
        (cornerWingsQR k).2.2.1, (cornerWingsQR k).2.2.2, pHi k⟩) (cornerVec6 k y1 y4)
      + (qrToQ cC38 : ℝ) := by
    unfold oxGenFCfg cornerOxCfg oxGenF cornerVec6
    simp only [vec6, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, add_zero, dZero,
      Int.cast_zero, Nat.cast_zero, zero_add, zero_div, Rat.cast_zero]
    have hB' : ((((cB38.n : ℚ) / ((cB38.d : ℚ) + 1) : ℚ) : ℝ)) =
        (1 - t) * ((((cdLo.n : ℚ) / ((cdLo.d : ℚ) + 1) : ℚ) : ℝ)) +
        t * ((((cdHi.n : ℚ) / ((cdHi.d : ℚ) + 1) : ℚ) : ℝ)) := hB_eq
    have hC' : ((((cC38.n : ℚ) / ((cC38.d : ℚ) + 1) : ℚ) : ℝ)) = (qrToQ cC38 : ℝ) := rfl
    rw [hB', hC']; ring
  rw [hlin]
  have hge : (1 - t) * evalPoly2D (pLo k) y1 y4 + t * evalPoly2D (pHi k) y1 y4 ≤
      (1 - t) * oxGenFCfg (cornerOxCfg ⟨false, lm1, true, cdLo, (cornerWingsQR k).1, (cornerWingsQR
          k).2.1,
        (cornerWingsQR k).2.2.1, (cornerWingsQR k).2.2.2, pLo k⟩) (cornerVec6 k y1 y4)
      + t * oxGenFCfg (cornerOxCfg ⟨false, lm1, true, cdHi, (cornerWingsQR k).1, (cornerWingsQR
        k).2.1,
        (cornerWingsQR k).2.2.1, (cornerWingsQR k).2.2.2, pHi k⟩) (cornerVec6 k y1 y4) :=
    add_le_add (mul_le_mul_of_nonneg_left (le_of_lt h1) (by linarith)) (mul_le_mul_of_nonneg_left
      (le_of_lt h2) ht0)
  linarith

private theorem rm1_3848_branch_L (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (hy1 : y1 ≤ (2.52 : ℝ))
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun - 0.161517 + 0.119482 * dihY y1 y2 y3 y4 y5 y6 > 0 := by
  have hmn := Kepler.NliBanks17.nb17_two_hminus_bounds
  let cfg : OxDebtCfg := ⟨false, false, vec6 true true true true true true, cB38, dZero, dZero,
    cC38⟩
  have hrootB : checkDerivRootB cfg root_QH_L_merged_d2_lo = true :=
    rootB_of_d2 rfl Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_lo_Tree.hrootB
  have hd2 : ∀ x, (tBox root_QH_L_merged_d2_lo).mem x → 0 < oxD2WingTarget cfg x := by
    intro x hx
    exact oxD2WingTarget_pos_of_endpoints (cfgLo := cfg_QH_L_merged_d2_lo) (cfgHi :=
      cfg_QH_L_merged_d2_hi)
      rfl rfl rfl rfl
      (by dsimp [cfg_QH_L_merged_d2_lo, cfg, cB38]; simp only [qrVal_eq_div]; norm_num)
      (by dsimp [cfg_QH_L_merged_d2_hi, cfg, cB38]; simp only [qrVal_eq_div]; norm_num)
      (d2_QH_L_lo x hx) (d2_QH_L_hi x hx)
  have hwing := fun {y : ℝ} (hl : 2 ≤ y) (hh : y ≤ 2 * hminus) => rm1_wing_mem hl hh
  have hmem : (tBox root_QH_L_merged_d2_lo).mem (vec6 y1 y2 y3 y4 y5 y6) := by
    intro i; fin_cases i
    · change (qrToQ (root_QH_L_merged_d2_lo.lo 0) : ℝ) ≤ y1 ∧ y1 ≤ (qrToQ (root_QH_L_merged_d2_lo.hi
      0) : ℝ)
      dsimp [root_QH_L_merged_d2_lo, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith
        [hmn.1]
    · exact hwing h2l h2h
    · exact hwing h3l h3h
    · change (qrToQ (root_QH_L_merged_d2_lo.lo 3) : ℝ) ≤ y4 ∧ y4 ≤ (qrToQ (root_QH_L_merged_d2_lo.hi
      3) : ℝ)
      dsimp [root_QH_L_merged_d2_lo, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith
        [hmn.2]
    · exact hwing h5l h5h
    · exact hwing h6l h6h
  have hcor : ∀ k : Fin 7, 0 < oxGenFCfg cfg (cornerVec6 k y1 y4) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      have hc0 := oxCorner2D_gt_poly_analytic56 cfg_3848_Q_L_0 root2_Q_L
        Kepler.Nli.Masters.Shards.RM1_M2D_Tree.batches_3848_QL
        Kepler.Nli.Masters.Shards.RM1_M2D_Tree.tree_3848_QL
        Kepler.Nli.Masters.Shards.RM1_M2D_Tree.hroot_3848_QL
        Kepler.Nli.Masters.Shards.RM1_M2D_Tree.hbatches_3848_QL
        Kepler.Nli.Masters.Shards.RM1_M2D_Tree.htree_3848_QL y1 y4
        (by dsimp [root2_Q_L, vec2]; rw [qrVal_eq_div]; linarith [hmn.1])
        (by dsimp [root2_Q_L, vec2]; rw [qrVal_eq_div]; linarith)
        (by dsimp [root2_Q_L, vec2]; rw [qrVal_eq_div]; linarith)
        (by dsimp [root2_Q_L, vec2]; rw [qrVal_eq_div]; linarith [hmn.2])
      dsimp only [oxGenFCfg, cornerOxCfg, oxGenF, evalPoly2D, cfg_3848_Q_L_0, poly_3848_0,
        cfg, cornerVec6, cornerWingsQR] at hc0 ⊢
      simp only [vec6, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, add_zero, dZero,
        Int.cast_zero, Nat.cast_zero, zero_add, zero_div, Rat.cast_zero, cB38, cC38, qrVal_eq_div]
          at hc0 ⊢
      norm_num at hc0 ⊢; linarith
    · obtain ⟨_, _, t, ht0, ht1, hB_eq, hball⟩ :=
        checkSliceNon0Corners_sound bern_3848804089_non0_QL
      have hb := hball k hk0 y1 y4
        (by rw [qrToQ_eq_div]; linarith [hmn.1]) (by rw [qrToQ_eq_div]; linarith)
        (by rw [qrToQ_eq_div]; linarith) (by rw [qrToQ_eq_div]; linarith [hmn.2])
      have h1 := m2d_Q_L_lo_reuse k y1 y4
        (by dsimp [root2_Q_L, vec2]; rw [qrToQ_eq_div]; linarith [hmn.1])
        (by dsimp [root2_Q_L, vec2]; rw [qrToQ_eq_div]; linarith)
        (by dsimp [root2_Q_L, vec2]; rw [qrToQ_eq_div]; linarith)
        (by dsimp [root2_Q_L, vec2]; rw [qrToQ_eq_div]; linarith [hmn.2])
      have h2 := m2d_RM1_Q_L_hi k y1 y4
        (by dsimp [root2_Q_L, vec2]; rw [qrToQ_eq_div]; linarith [hmn.1])
        (by dsimp [root2_Q_L, vec2]; rw [qrToQ_eq_div]; linarith)
        (by dsimp [root2_Q_L, vec2]; rw [qrToQ_eq_div]; linarith)
        (by dsimp [root2_Q_L, vec2]; rw [qrToQ_eq_div]; linarith [hmn.2])
      have hpLo_eq : pLo_RM1_Q_L k = pLo_Q_L k := by
        fin_cases k <;> first | exact absurd rfl hk0 | rfl
      rw [hpLo_eq] at h1
      have hp_eq : pHi_RM1_Q_L k = pHi_Q_L k := by
        fin_cases k <;> first | exact absurd rfl hk0 | rfl
      rw [hp_eq] at h2
      simp only [Bool.false_eq_true, ↓reduceIte, qrToQ_dZero, zero_mul, add_zero] at hb
      exact rm1_3848_non0_pt true cdLo_Q_L cdHi_Q_L pLo_Q_L pHi_Q_L k y1 y4 t ht0 ht1 hB_eq hb h1 h2
  exact rm1_3848_fin y1 y2 y3 y4 y5 y6 true (ox_wing_collapse_7corners_pt_d2 cfg
    root_QH_L_merged_d2_lo hrootB rfl
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hd2 hmem hcor)

private theorem rm1_3848_branch_H (y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : ¬ y1 ≤ (2.52 : ℝ)) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun - 0.161517 + 0.119482 * dihY y1 y2 y3 y4 y5 y6 > 0 := by
  have hmn := Kepler.NliBanks17.nb17_two_hminus_bounds
  have hp : hplus = (1.3254 : ℝ) := rfl
  let cfg : OxDebtCfg := ⟨false, false, vec6 false true true true true true, cB38, dZero, dZero,
    cC38⟩
  have hrootB : checkDerivRootB cfg root_QH_H_merged_d2_lo = true :=
    rootB_of_d2 rfl Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_Tree.hrootB
  have hd2 : ∀ x, (tBox root_QH_H_merged_d2_lo).mem x → 0 < oxD2WingTarget cfg x := by
    intro x hx
    exact oxD2WingTarget_pos_of_endpoints (cfgLo := cfg_QH_H_merged_d2_lo) (cfgHi :=
      cfg_QH_H_merged_d2_hi)
      rfl rfl rfl rfl
      (by dsimp [cfg_QH_H_merged_d2_lo, cfg, cB38]; simp only [qrVal_eq_div]; norm_num)
      (by dsimp [cfg_QH_H_merged_d2_hi, cfg, cB38]; simp only [qrVal_eq_div]; norm_num)
      (d2_QH_H_lo x hx) (d2_QH_H_hi x hx)
  have hwing := fun {y : ℝ} (hl : 2 ≤ y) (hh : y ≤ 2 * hminus) => rm1_wing_mem hl hh
  have hmem : (tBox root_QH_H_merged_d2_lo).mem (vec6 y1 y2 y3 y4 y5 y6) := by
    intro i; fin_cases i
    · change (qrToQ (root_QH_H_merged_d2_lo.lo 0) : ℝ) ≤ y1 ∧ y1 ≤ (qrToQ (root_QH_H_merged_d2_lo.hi
      0) : ℝ)
      dsimp [root_QH_H_merged_d2_lo, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith [hp]
    · exact hwing h2l h2h
    · exact hwing h3l h3h
    · change (qrToQ (root_QH_H_merged_d2_lo.lo 3) : ℝ) ≤ y4 ∧ y4 ≤ (qrToQ (root_QH_H_merged_d2_lo.hi
      3) : ℝ)
      dsimp [root_QH_H_merged_d2_lo, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith
        [hmn.2]
    · exact hwing h5l h5h
    · exact hwing h6l h6h
  have hcor : ∀ k : Fin 7, 0 < oxGenFCfg cfg (cornerVec6 k y1 y4) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      have hc0 := oxCorner2D_gt_poly_analytic56 cfg_3848_Q_H_0 root2_Q_H
        Kepler.Nli.Masters.Shards.RM1_M2D_Tree.batches_3848_QH
        Kepler.Nli.Masters.Shards.RM1_M2D_Tree.tree_3848_QH
        Kepler.Nli.Masters.Shards.RM1_M2D_Tree.hroot_3848_QH
        Kepler.Nli.Masters.Shards.RM1_M2D_Tree.hbatches_3848_QH
        Kepler.Nli.Masters.Shards.RM1_M2D_Tree.htree_3848_QH y1 y4
        (by dsimp [root2_Q_H, vec2]; rw [qrVal_eq_div]; linarith)
        (by dsimp [root2_Q_H, vec2]; rw [qrVal_eq_div]; linarith [hp])
        (by dsimp [root2_Q_H, vec2]; rw [qrVal_eq_div]; linarith)
        (by dsimp [root2_Q_H, vec2]; rw [qrVal_eq_div]; linarith [hmn.2])
      dsimp only [oxGenFCfg, cornerOxCfg, oxGenF, evalPoly2D, cfg_3848_Q_H_0, poly_3848_0,
        cfg, cornerVec6, cornerWingsQR] at hc0 ⊢
      simp only [vec6, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, add_zero, dZero,
        Int.cast_zero, Nat.cast_zero, zero_add, zero_div, Rat.cast_zero, cB38, cC38, qrVal_eq_div]
          at hc0 ⊢
      norm_num at hc0 ⊢; linarith
    · obtain ⟨_, _, t, ht0, ht1, hB_eq, hball⟩ :=
        checkSliceNon0Corners_sound bern_3848804089_non0_QH
      have hb := hball k hk0 y1 y4
        (by rw [qrToQ_eq_div]; linarith) (by rw [qrToQ_eq_div]; linarith [hp])
        (by rw [qrToQ_eq_div]; linarith) (by rw [qrToQ_eq_div]; linarith [hmn.2])
      have h1 := m2d_Q_H_lo_reuse k y1 y4
        (by dsimp [root2_Q_H, vec2]; rw [qrToQ_eq_div]; linarith)
        (by dsimp [root2_Q_H, vec2]; rw [qrToQ_eq_div]; linarith [hp])
        (by dsimp [root2_Q_H, vec2]; rw [qrToQ_eq_div]; linarith)
        (by dsimp [root2_Q_H, vec2]; rw [qrToQ_eq_div]; linarith [hmn.2])
      have h2 := m2d_RM1_Q_H_hi k y1 y4
        (by dsimp [root2_Q_H, vec2]; rw [qrToQ_eq_div]; linarith)
        (by dsimp [root2_Q_H, vec2]; rw [qrToQ_eq_div]; linarith [hp])
        (by dsimp [root2_Q_H, vec2]; rw [qrToQ_eq_div]; linarith)
        (by dsimp [root2_Q_H, vec2]; rw [qrToQ_eq_div]; linarith [hmn.2])
      have hpLo_eq : pLo_RM1_Q_H k = pLo_Q_H k := by
        fin_cases k <;> first | exact absurd rfl hk0 | rfl
      rw [hpLo_eq] at h1
      have hp_eq : pHi_RM1_Q_H k = pHi_Q_H k := by
        fin_cases k <;> first | exact absurd rfl hk0 | rfl
      rw [hp_eq] at h2
      simp only [Bool.false_eq_true, ↓reduceIte, qrToQ_dZero, zero_mul, add_zero] at hb
      exact rm1_3848_non0_pt false cdLo_Q_H cdHi_Q_H pLo_Q_H pHi_Q_H k y1 y4 t ht0 ht1 hB_eq hb h1
        h2
  exact rm1_3848_fin y1 y2 y3 y4 y5 y6 false (ox_wing_collapse_7corners_pt_d2 cfg
    root_QH_H_merged_d2_lo hrootB rfl
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hd2 hmem hcor)

/-- RM1 #6: verbatim `nliRestQITNPEA3848804089 : bank_QITNPEA3848804089`
(reuses Pilot 1 `QH_L + QH_H` wing concavity + 6 non-`c0` corners + 25 2D `PJet 2` leaves at
`c0_0000`). -/
theorem nliRestQITNPEA3848804089_proved : bank_QITNPEA3848804089 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  by_cases hy1 : y1 ≤ (2.52 : ℝ)
  · exact rm1_3848_branch_L y1 y2 y3 y4 y5 y6 h1l hy1 h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  · exact rm1_3848_branch_H y1 y2 y3 y4 y5 y6 hy1 h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

end Kepler.Nli.Masters.RM1_RestQ6
