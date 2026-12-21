/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.MasterM2
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.WingAA1Sound
public import LeanPool.Kepler.Nli.Masters.MastersAnalytic56Sound
public import LeanPool.Kepler.Nli.Engines.RestCompact.Gamma3fAnalytic56Sound
public import LeanPool.Kepler.Nli.Masters.RM5GlfSupercrit
public import LeanPool.Kepler.Nli.Masters.Shards.RM2WingHLHB0Tree
public import LeanPool.Kepler.Nli.Masters.Shards.RM2WingHHHB0Tree
public import LeanPool.Kepler.Nli.Masters.Shards.RM25400bG3fL
public import LeanPool.Kepler.Nli.Banks.Rest.NliBanks17
public import LeanPool.Kepler.Text.Packing.PA21.Tsk034Capstone

/-!
# RM2Rest HQB0

Kepler.Nli.Masters.RM2_RestHQB0 — Master RM2 (Pilot-1 `M2`/`M3` + `B = 0` Wing Extension).

Absorbs BOTH `Rest` HQ `B = 0` debts (completely eliminating `SH_DFERM_MSSMSS`!):
  1. Verbatim `bank_GLFVCVK4a8328676778` (`nliRestGLFVCVK4a8328676778_proved`)
  2. Verbatim `bank_QITNPEA5400790175b` (`nliRestQITNPEA5400790175b_proved`)
     - `y4 ∈ [2h⁻, 2h⁺]`: `gamma4/2 > 0.0017` via `B = 0` wing concavity + 2D `PJet 2`
     - `y4 ∈ [2h⁺, √8]`: `gamma4/2 > 0.0057 ∨ rad2X > 2` in 1 line from
     `RM5_GlfSupercrit.rm5_master`!
     - `gamma3f(y1, y2, y6, √2, lmfun) > 0.009 ∨ eta_y^2 > 1.34^2`: 3D `Flat56`
     (`RM2_5400b_G3f{L,H}`)!

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/

@[expose] public section


namespace Kepler.Nli.Masters.RM2_RestHQB0


open OxI Kepler.Text
open Kepler.Nli.Engines.OxCompact
open Kepler.Nli.Engines.FlatJet56
open Kepler.Nli.Engines.LpCompact (checkLpTreeFlat56 checkLpTreeFlat56_sound)
open Kepler.Nli.OxCompact.Masters
open Kepler.Nli.OxCompact.Masters.Shards.WingCfg
open Kepler.Nli.OxCompact.Masters.Shards.M2DCfg
open Kepler.Nli.Masters
open Kepler.Nli.Masters.Shards
open Kepler.Nli.Masters.Shards.RM2_Cfg
open Kepler.Nli.Masters.Shards.RM2_Bern

/-! ## 1. `B = 0` Wing Concavity on `H_LH` and `H_HH` (and `H_LL`, `H_HL` via Pilot 1!) -/

private theorem d2_H_LH_B0 : ∀ x, (tBox root_H_LH_B0).mem x → 0 < oxD2WingTarget cfg_H_LH_B0 x :=
  oxD2Wing_pos_of_aa1 cfg_H_LH_B0 root_H_LH_B0
    Kepler.Nli.Masters.Shards.RM2_Wing_H_LH_B0_Tree.batches
    Kepler.Nli.Masters.Shards.RM2_Wing_H_LH_B0_Tree.tree
    Kepler.Nli.Masters.Shards.RM2_Wing_H_LH_B0_Tree.hbatches
    Kepler.Nli.Masters.Shards.RM2_Wing_H_LH_B0_Tree.htree

private theorem d2_H_HH_B0 : ∀ x, (tBox root_H_HH_B0).mem x → 0 < oxD2WingTarget cfg_H_HH_B0 x :=
  oxD2Wing_pos_of_aa1 cfg_H_HH_B0 root_H_HH_B0
    Kepler.Nli.Masters.Shards.RM2_Wing_H_HH_B0_Tree.batches
    Kepler.Nli.Masters.Shards.RM2_Wing_H_HH_B0_Tree.tree
    Kepler.Nli.Masters.Shards.RM2_Wing_H_HH_B0_Tree.hbatches
    Kepler.Nli.Masters.Shards.RM2_Wing_H_HH_B0_Tree.htree

private theorem evalPoly2D_poly_8328 (y1 y4 : ℝ) :
    evalPoly2D poly_8328 y1 y4 = -betaBumpForceY y1 0 0 y4 0 0 := by
  unfold evalPoly2D poly_8328 betaBumpForceY bump
  simp only [qrVal_eq_div, h0, hplus]
  norm_num; ring

private theorem evalPoly2D_poly_5400b (y1 y4 : ℝ) :
    evalPoly2D poly_5400b y1 y4 = (17 / 10000 : ℝ) := by
  unfold evalPoly2D poly_5400b
  simp only [qrVal_eq_div]
  norm_num

private theorem rootB_of_d2 {cfg1 cfg2 : OxDebtCfg} {root : CBox6}
    (hlm : cfg1.lmMask = cfg2.lmMask)
    (h : checkD2WingRootB cfg2 root = true) : checkDerivRootB cfg1 root = true := by
  rw [checkDerivRootB_congr_lmMask hlm, ← checkDerivRootCoreB_eq]
  unfold checkD2WingRootB at h
  exact ((Bool.and_eq_true _ _).mp h).2

private theorem rm2_wing_mem {y : ℝ} (h2l : 2 ≤ y) (h2h : y ≤ 2 * hminus) :
    (qrToQ wLoQR : ℝ) ≤ y ∧ y ≤ (qrToQ wHiQR : ℝ) := by
  have hmn := Kepler.NliBanks17.nb17_two_hminus_bounds
  dsimp [wLoQR, wHiQR]; simp only [qrToQ_eq_div]; constructor <;> linarith [hmn.2]

private theorem tBox_mem_wing4 {b : CBox6}
    (h1l : b.lo 1 = wLoQR) (h1h : b.hi 1 = wHiQR)
    (h2l : b.lo 2 = wLoQR) (h2h : b.hi 2 = wHiQR)
    (h4l : b.lo 4 = wLoQR) (h4h : b.hi 4 = wHiQR)
    (h5l : b.lo 5 = wLoQR) (h5h : b.hi 5 = wHiQR)
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : (qrToQ (b.lo 0) : ℝ) ≤ y1 ∧ y1 ≤ (qrToQ (b.hi 0) : ℝ))
    (hy2 : 2 ≤ y2 ∧ y2 ≤ 2 * hminus)
    (hy3 : 2 ≤ y3 ∧ y3 ≤ 2 * hminus)
    (hy4 : (qrToQ (b.lo 3) : ℝ) ≤ y4 ∧ y4 ≤ (qrToQ (b.hi 3) : ℝ))
    (hy5 : 2 ≤ y5 ∧ y5 ≤ 2 * hminus)
    (hy6 : 2 ≤ y6 ∧ y6 ≤ 2 * hminus) :
    (tBox b).mem (vec6 y1 y2 y3 y4 y5 y6) := by
  intro i; fin_cases i
  · exact hy1
  · change (qrToQ (b.lo 1) : ℝ) ≤ y2 ∧ y2 ≤ (qrToQ (b.hi 1) : ℝ)
    rw [h1l, h1h]; exact rm2_wing_mem hy2.1 hy2.2
  · change (qrToQ (b.lo 2) : ℝ) ≤ y3 ∧ y3 ≤ (qrToQ (b.hi 2) : ℝ)
    rw [h2l, h2h]; exact rm2_wing_mem hy3.1 hy3.2
  · exact hy4
  · change (qrToQ (b.lo 4) : ℝ) ≤ y5 ∧ y5 ≤ (qrToQ (b.hi 4) : ℝ)
    rw [h4l, h4h]; exact rm2_wing_mem hy5.1 hy5.2
  · change (qrToQ (b.lo 5) : ℝ) ≤ y6 ∧ y6 ≤ (qrToQ (b.hi 5) : ℝ)
    rw [h5l, h5h]; exact rm2_wing_mem hy6.1 hy6.2

private theorem rm2_8328_corner (cfg : OxDebtCfg) (hcfg_g : cfg.gHalf = true) (hcfg_hb : cfg.hasBump
  = true)
    (hcfg_b : cfg.cB = dZero) (hcfg_a : cfg.cA = dZero) (hcfg_bb : cfg.cBb = dZero) (hcfg_c : cfg.cC
      = dZero)
    (k : Fin 7) (c : Poly2DCfg) (root2 : CBox2) (batches : List (List Leaf2D)) (tree : Tree2DS)
    (hroot : checkCornerRoot2DB c root2 = true)
    (hbatches : ∀ b ∈ batches, checkLeaf2DBatchAnalytic56 c root2 b = true)
    (htree : checkTree2DStream batches root2 tree = true)
    (hc_g : c.gHalf = true) (hc_b : c.cB = dZero)
    (hc_w2 : c.w2 = (cornerWingsQR k).1) (hc_w3 : c.w3 = (cornerWingsQR k).2.1)
    (hc_w5 : c.w5 = (cornerWingsQR k).2.2.1) (hc_w6 : c.w6 = (cornerWingsQR k).2.2.2)
    (hc_p : c.poly = poly_8328)
    (y1 y4 : ℝ) (h1l : (qrToQ (root2.lo 0) : ℝ) ≤ y1) (h1h : y1 ≤ (qrToQ (root2.hi 0) : ℝ))
    (h4l : (qrToQ (root2.lo 1) : ℝ) ≤ y4) (h4h : y4 ≤ (qrToQ (root2.hi 1) : ℝ)) :
    0 < oxGenFCfg cfg (cornerVec6 k y1 y4) := by
  have hlt := oxCorner2D_gt_poly_analytic56 c root2 batches tree hroot hbatches htree y1 y4 h1l h1h
    h4l h4h
  rw [hc_p, evalPoly2D_poly_8328, hc_w2, hc_w3, hc_w5, hc_w6] at hlt
  unfold cornerOxCfg oxGenFCfg oxGenF at hlt
  unfold oxGenFCfg oxGenF cornerVec6
  have hqr : ∀ q : QR, (qrVal q : ℝ) = (qrToQ q : ℝ) := fun _ => rfl
  simp only [hc_g, hc_b, hcfg_g, hcfg_hb, hcfg_b, hcfg_a, hcfg_bb, hcfg_c, Bool.false_eq_true,
    ↓reduceIte,
    vec6, dZero, Int.cast_zero, Nat.cast_zero, zero_add, zero_div, Rat.cast_zero,
    zero_mul, add_zero, hqr] at hlt ⊢
  unfold betaBumpForceY at hlt; linarith

private theorem rm2_8328_H_LH (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1y : y1 ≤ (2.52 : ℝ))
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4y : ¬ y4 ≤ (2.52 : ℝ)) (h4h : y4 ≤ 2 * hplus)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    0 < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + betaBumpForceY y1 y2 y3 y4 y5 y6 := by
  have hmn := Kepler.NliBanks17.nb17_two_hminus_bounds
  have hp : hplus = (1.3254 : ℝ) := rfl
  let cfg : OxDebtCfg := ⟨true, true, vec6 true true true false true true, dZero, dZero, dZero,
    dZero⟩
  have hrootB : checkDerivRootB cfg root_H_LH_B0 = true :=
    rootB_of_d2 rfl Kepler.Nli.Masters.Shards.RM2_Wing_H_LH_B0_Tree.hrootB
  have hd2 : ∀ x, (tBox root_H_LH_B0).mem x → 0 < oxD2WingTarget cfg x := fun x hx => by
    rw [oxD2WingTarget_congr (cfg1 := cfg) (cfg2 := cfg_H_LH_B0) rfl rfl rfl]
    exact d2_H_LH_B0 x hx
  have hmem : (tBox root_H_LH_B0).mem (vec6 y1 y2 y3 y4 y5 y6) :=
    tBox_mem_wing4 rfl rfl rfl rfl rfl rfl rfl rfl
      (by dsimp [root_H_LH_B0, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith [hmn.1])
      ⟨h2l, h2h⟩ ⟨h3l, h3h⟩
      (by dsimp [root_H_LH_B0, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith [hp])
      ⟨h5l, h5h⟩ ⟨h6l, h6h⟩
  have hcor : ∀ k : Fin 7, 0 < oxGenFCfg cfg (cornerVec6 k y1 y4) := by
    have h1l' : (qrToQ (root2_H_LH_neg.lo 0) : ℝ) ≤ y1 := by dsimp [root2_H_LH_neg, vec2]; rw
      [qrToQ_eq_div]; linarith [hmn.1]
    have h1h' : y1 ≤ (qrToQ (root2_H_LH_neg.hi 0) : ℝ) := by dsimp [root2_H_LH_neg, vec2]; rw
      [qrToQ_eq_div]; linarith
    have h4l' : (qrToQ (root2_H_LH_neg.lo 1) : ℝ) ≤ y4 := by dsimp [root2_H_LH_neg, vec2]; rw
      [qrToQ_eq_div]; linarith
    have h4h' : y4 ≤ (qrToQ (root2_H_LH_neg.hi 1) : ℝ) := by dsimp [root2_H_LH_neg, vec2]; rw
      [qrToQ_eq_div]; linarith [hp]
    intro k; fin_cases k
    · exact rm2_8328_corner cfg rfl rfl rfl rfl rfl rfl 0 cfg_8328_H_LH_0 root2_H_LH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_LH_0
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_8328_H_LH_0
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_LH_0 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_8328_corner cfg rfl rfl rfl rfl rfl rfl 1 cfg_8328_H_LH_1 root2_H_LH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_LH_1
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_8328_H_LH_1
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_LH_1 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_8328_corner cfg rfl rfl rfl rfl rfl rfl 2 cfg_8328_H_LH_2 root2_H_LH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_LH_2
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_8328_H_LH_2
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_LH_2 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_8328_corner cfg rfl rfl rfl rfl rfl rfl 3 cfg_8328_H_LH_3 root2_H_LH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_LH_3
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_8328_H_LH_3
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_LH_3 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_8328_corner cfg rfl rfl rfl rfl rfl rfl 4 cfg_8328_H_LH_4 root2_H_LH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_LH_4
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_8328_H_LH_4
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_LH_4 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_8328_corner cfg rfl rfl rfl rfl rfl rfl 5 cfg_8328_H_LH_5 root2_H_LH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_LH_5
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_8328_H_LH_5
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_LH_5 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_8328_corner cfg rfl rfl rfl rfl rfl rfl 6 cfg_8328_H_LH_6 root2_H_LH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_LH_6
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_8328_H_LH_6
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_LH_6 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
  have h := ox_wing_collapse_7corners_pt_d2 cfg root_H_LH_B0 hrootB rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl,
    rfl, rfl, rfl⟩ hd2 hmem hcor
  unfold oxGenFCfg oxGenF cfg at h
  simp only [vec6, ↓reduceIte, one_mul, zero_mul, add_zero, dZero,
    Int.cast_zero, Nat.cast_zero, zero_add, zero_div, Rat.cast_zero] at h
  unfold betaBumpForceY; linarith

private theorem rm2_8328_H_HH (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1y : ¬ y1 ≤ (2.52 : ℝ)) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4y : ¬ y4 ≤ (2.52 : ℝ)) (h4h : y4 ≤ 2 * hplus)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    0 < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + betaBumpForceY y1 y2 y3 y4 y5 y6 := by
  have hp : hplus = (1.3254 : ℝ) := rfl
  let cfg : OxDebtCfg := ⟨true, true, vec6 false true true false true true, dZero, dZero, dZero,
    dZero⟩
  have hrootB : checkDerivRootB cfg root_H_HH_B0 = true :=
    rootB_of_d2 rfl Kepler.Nli.Masters.Shards.RM2_Wing_H_HH_B0_Tree.hrootB
  have hd2 : ∀ x, (tBox root_H_HH_B0).mem x → 0 < oxD2WingTarget cfg x := fun x hx => by
    rw [oxD2WingTarget_congr (cfg1 := cfg) (cfg2 := cfg_H_HH_B0) rfl rfl rfl]
    exact d2_H_HH_B0 x hx
  have hmem : (tBox root_H_HH_B0).mem (vec6 y1 y2 y3 y4 y5 y6) :=
    tBox_mem_wing4 rfl rfl rfl rfl rfl rfl rfl rfl
      (by dsimp [root_H_HH_B0, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith [hp])
      ⟨h2l, h2h⟩ ⟨h3l, h3h⟩
      (by dsimp [root_H_HH_B0, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith [hp])
      ⟨h5l, h5h⟩ ⟨h6l, h6h⟩
  have hcor : ∀ k : Fin 7, 0 < oxGenFCfg cfg (cornerVec6 k y1 y4) := by
    have h1l' : (qrToQ (root2_H_HH_neg.lo 0) : ℝ) ≤ y1 := by dsimp [root2_H_HH_neg, vec2]; rw
      [qrToQ_eq_div]; linarith
    have h1h' : y1 ≤ (qrToQ (root2_H_HH_neg.hi 0) : ℝ) := by dsimp [root2_H_HH_neg, vec2]; rw
      [qrToQ_eq_div]; linarith [hp]
    have h4l' : (qrToQ (root2_H_HH_neg.lo 1) : ℝ) ≤ y4 := by dsimp [root2_H_HH_neg, vec2]; rw
      [qrToQ_eq_div]; linarith
    have h4h' : y4 ≤ (qrToQ (root2_H_HH_neg.hi 1) : ℝ) := by dsimp [root2_H_HH_neg, vec2]; rw
      [qrToQ_eq_div]; linarith [hp]
    intro k; fin_cases k
    · exact rm2_8328_corner cfg rfl rfl rfl rfl rfl rfl 0 cfg_8328_H_HH_0 root2_H_HH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_HH_0
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_8328_H_HH_0
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_HH_0 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_8328_corner cfg rfl rfl rfl rfl rfl rfl 1 cfg_8328_H_HH_1 root2_H_HH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_HH_1
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_8328_H_HH_1
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_HH_1 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_8328_corner cfg rfl rfl rfl rfl rfl rfl 2 cfg_8328_H_HH_2 root2_H_HH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_HH_2
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_8328_H_HH_2
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_HH_2 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_8328_corner cfg rfl rfl rfl rfl rfl rfl 3 cfg_8328_H_HH_3 root2_H_HH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_HH_3
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_8328_H_HH_3
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_HH_3 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_8328_corner cfg rfl rfl rfl rfl rfl rfl 4 cfg_8328_H_HH_4 root2_H_HH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_HH_4
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_8328_H_HH_4
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_HH_4 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_8328_corner cfg rfl rfl rfl rfl rfl rfl 5 cfg_8328_H_HH_5 root2_H_HH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_HH_5
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_8328_H_HH_5
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_HH_5 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_8328_corner cfg rfl rfl rfl rfl rfl rfl 6 cfg_8328_H_HH_6 root2_H_HH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_HH_6
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_8328_H_HH_6
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_HH_6 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
  have h := ox_wing_collapse_7corners_pt_d2 cfg root_H_HH_B0 hrootB rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl,
    rfl, rfl, rfl⟩ hd2 hmem hcor
  unfold oxGenFCfg oxGenF cfg at h
  simp only [vec6, ↓reduceIte, one_mul, zero_mul, add_zero, dZero,
    Int.cast_zero, Nat.cast_zero, zero_add, zero_div, Rat.cast_zero] at h
  unfold betaBumpForceY; linarith

/-! ## 2. RM2 #1: Verbatim `nliRestGLFVCVK4a8328676778 : bank_GLFVCVK4a8328676778` -/

theorem nliRestGLFVCVK4a8328676778_proved : bank_GLFVCVK4a8328676778 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hmn := Kepler.NliBanks17.nb17_two_hminus_bounds
  have hp : hplus = (1.3254 : ℝ) := rfl
  norm_num at hmn hp
  have hwing : ∀ {y : ℝ}, 2 ≤ y → y ≤ 2 * hminus → (qrToQ wLoQR : ℝ) ≤ y ∧ y ≤ (qrToQ wHiQR : ℝ) :=
    by
    intro y hl hh; dsimp [wLoQR, wHiQR]; simp only [qrToQ_eq_div]; constructor <;> linarith [hmn.2]
  left
  by_cases hy4 : y4 ≤ (2.52 : ℝ)
  · by_cases hy1 : y1 ≤ (2.52 : ℝ)
    · have h := master_H_LL bern_8328_H_LL
        (by dsimp [root2_H_LL, vec2]; simp only [qrToQ_eq_div]; norm_num)
        (by dsimp [root2_H_LL, vec2]; simp only [qrToQ_eq_div]; norm_num)
        (x := vec6 y1 y2 y3 y4 y5 y6)
        (by dsimp [vec6]; rw [qrToQ_eq_div, qrToQ_eq_div]; constructor <;> linarith [hmn.1])
        (hwing h2l h2h) (hwing h3l h3h)
        (by dsimp [vec6]; rw [qrToQ_eq_div, qrToQ_eq_div]; constructor <;> linarith [hmn.1])
        (hwing h5l h5h) (hwing h6l h6h)
      unfold oxGenFCfg oxGenF at h
      simp only [vec6, ↓reduceIte, one_mul, zero_mul, add_zero, dZero,
        Int.cast_zero, Nat.cast_zero, zero_add, zero_div, Rat.cast_zero] at h
      unfold betaBumpForceY; linarith
    · have h := master_H_HL bern_8328_H_HL
        (by dsimp [root2_H_HL, vec2]; simp only [qrToQ_eq_div]; norm_num)
        (by dsimp [root2_H_HL, vec2]; simp only [qrToQ_eq_div]; norm_num)
        (x := vec6 y1 y2 y3 y4 y5 y6)
        (by dsimp [vec6]; rw [qrToQ_eq_div, qrToQ_eq_div]; constructor <;> linarith [hp])
        (hwing h2l h2h) (hwing h3l h3h)
        (by dsimp [vec6]; rw [qrToQ_eq_div, qrToQ_eq_div]; constructor <;> linarith [hmn.1])
        (hwing h5l h5h) (hwing h6l h6h)
      unfold oxGenFCfg oxGenF at h
      simp only [vec6, ↓reduceIte, one_mul, zero_mul, add_zero, dZero,
        Int.cast_zero, Nat.cast_zero, zero_add, zero_div, Rat.cast_zero] at h
      unfold betaBumpForceY; linarith
  · by_cases hy1 : y1 ≤ (2.52 : ℝ)
    · exact rm2_8328_H_LH y1 y2 y3 y4 y5 y6 h1l hy1 h2l h2h h3l h3h hy4 h4h h5l h5h h6l h6h
    · exact rm2_8328_H_HH y1 y2 y3 y4 y5 y6 hy1 h1h h2l h2h h3l h3h hy4 h4h h5l h5h h6l h6h

/-! ## 3. RM2 #2: `5400b` `y4 ∈ [2h⁻, 2h⁺]` (`gamma4/2 > 0.0017`) + 3D `gamma3f > 0.009 ∨ eta_y^2 >
1.34^2` -/

private noncomputable def cC54 : QR := ⟨(-17 : Int), 9999⟩

private theorem rm2_5400b_hC54 : (qrToQ cC54 : ℝ) = -(17 / 10000 : ℝ) := by
  dsimp [cC54]; rw [qrToQ_eq_div]; norm_num

private theorem rm2_5400b_hfin (y1 y2 y3 y4 y5 y6 : ℝ) (lm1 lm4 : Bool)
    (h : 0 < oxGenFCfg ⟨true, false, vec6 lm1 true true lm4 true true, dZero, dZero, dZero, cC54⟩
      (vec6 y1 y2 y3 y4 y5 y6)) :
    (0.0017 : ℝ) < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 := by
  have hC54' : ((((cC54.n : ℚ) / ((cC54.d : ℚ) + 1) : ℚ) : ℝ)) = -(17 / 10000 : ℝ) := rm2_5400b_hC54
  unfold oxGenFCfg oxGenF at h
  simp only [vec6, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, dZero,
    Int.cast_zero, Nat.cast_zero, zero_add, zero_div, Rat.cast_zero, hC54'] at h
  linarith

private theorem rm2_5400b_corner (lm1 lm4 : Bool) (k : Fin 7) (c : Poly2DCfg) (root2 : CBox2)
    (batches : List (List Leaf2D)) (tree : Tree2DS)
    (hroot : checkCornerRoot2DB c root2 = true)
    (hbatches : ∀ b ∈ batches, checkLeaf2DBatchAnalytic56 c root2 b = true)
    (htree : checkTree2DStream batches root2 tree = true)
    (h1 : c.gHalf = true) (h4 : c.cB = dZero)
    (h5 : c.w2 = (cornerWingsQR k).1) (h6 : c.w3 = (cornerWingsQR k).2.1)
    (h7 : c.w5 = (cornerWingsQR k).2.2.1) (h8 : c.w6 = (cornerWingsQR k).2.2.2)
    (h9 : c.poly = poly_5400b)
    (y1 y4 : ℝ) (h1l : (qrToQ (root2.lo 0) : ℝ) ≤ y1) (h1h : y1 ≤ (qrToQ (root2.hi 0) : ℝ))
    (h4l : (qrToQ (root2.lo 1) : ℝ) ≤ y4) (h4h : y4 ≤ (qrToQ (root2.hi 1) : ℝ)) :
    0 < oxGenFCfg ⟨true, false, vec6 lm1 true true lm4 true true, dZero, dZero, dZero, cC54⟩
      (cornerVec6 k y1 y4) := by
  have hlt := oxCorner2D_gt_poly_analytic56 c root2 batches tree hroot hbatches htree y1 y4 h1l h1h
    h4l h4h
  have hC54' : ((((cC54.n : ℚ) / ((cC54.d : ℚ) + 1) : ℚ) : ℝ)) = -(17 / 10000 : ℝ) := rm2_5400b_hC54
  have hqr : ∀ q : QR, (qrVal q : ℝ) = (qrToQ q : ℝ) := fun _ => rfl
  rw [h9, evalPoly2D_poly_5400b, h5, h6, h7, h8] at hlt
  unfold cornerOxCfg oxGenFCfg oxGenF at hlt
  unfold oxGenFCfg oxGenF cornerVec6
  simp only [h1, h4, Bool.false_eq_true, ↓reduceIte, vec6, dZero,
    Int.cast_zero, Nat.cast_zero, zero_add, zero_div, Rat.cast_zero,
    zero_mul, add_zero, hC54', hqr] at hlt ⊢
  linarith

private theorem rm2_5400b_H_LL (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1y : y1 ≤ (2.52 : ℝ))
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 * hminus ≤ y4) (h4y : y4 ≤ (2.52 : ℝ))
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    (0.0017 : ℝ) < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 := by
  have hmn := Kepler.NliBanks17.nb17_two_hminus_bounds
  let cfg : OxDebtCfg := ⟨true, false, vec6 true true true true true true, dZero, dZero, dZero,
    cC54⟩
  have hrootB : checkDerivRootB cfg root_QH_L_merged_d2_lo = true :=
    rootB_of_d2 rfl Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_lo_Tree.hrootB
  have hd2 : ∀ x, (tBox root_QH_L_merged_d2_lo).mem x → 0 < oxD2WingTarget cfg x := fun x hx =>
    oxD2WingTarget_pos_of_endpoints (cfgLo := cfgH_LL_d2_lo) (cfgHi := cfgH_LL_d2_hi) rfl rfl rfl
      rfl
      (by dsimp [cfgH_LL_d2_lo, cfg, dZero]; simp only [qrVal_eq_div]; norm_num)
      (by dsimp [cfgH_LL_d2_hi, cfg, dZero]; simp only [qrVal_eq_div]; norm_num)
      (d2_H_LL_lo x hx) (d2_H_LL_hi x hx)
  have hmem : (tBox root_QH_L_merged_d2_lo).mem (vec6 y1 y2 y3 y4 y5 y6) :=
    tBox_mem_wing4 rfl rfl rfl rfl rfl rfl rfl rfl
      (by dsimp [root_QH_L_merged_d2_lo, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith
        [hmn.1])
      ⟨h2l, h2h⟩ ⟨h3l, h3h⟩
      (by dsimp [root_QH_L_merged_d2_lo, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith
        [hmn.1])
      ⟨h5l, h5h⟩ ⟨h6l, h6h⟩
  have hcor : ∀ k : Fin 7, 0 < oxGenFCfg cfg (cornerVec6 k y1 y4) := by
    have h1l' : (qrToQ (root2_H_LL.lo 0) : ℝ) ≤ y1 := by dsimp [root2_H_LL, vec2]; rw
      [qrToQ_eq_div]; linarith [hmn.1]
    have h1h' : y1 ≤ (qrToQ (root2_H_LL.hi 0) : ℝ) := by dsimp [root2_H_LL, vec2]; rw
      [qrToQ_eq_div]; linarith
    have h4l' : (qrToQ (root2_H_LL.lo 1) : ℝ) ≤ y4 := by dsimp [root2_H_LL, vec2]; rw
      [qrToQ_eq_div]; linarith [hmn.1]
    have h4h' : y4 ≤ (qrToQ (root2_H_LL.hi 1) : ℝ) := by dsimp [root2_H_LL, vec2]; rw
      [qrToQ_eq_div]; linarith
    intro k; fin_cases k
    · exact rm2_5400b_corner true true 0 cfg_5400b_H_LL_0 root2_H_LL _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LL_0
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_LL_0
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LL_0 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner true true 1 cfg_5400b_H_LL_1 root2_H_LL _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LL_1
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_LL_1
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LL_1 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner true true 2 cfg_5400b_H_LL_2 root2_H_LL _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LL_2
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_LL_2
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LL_2 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner true true 3 cfg_5400b_H_LL_3 root2_H_LL _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LL_3
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_LL_3
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LL_3 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner true true 4 cfg_5400b_H_LL_4 root2_H_LL _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LL_4
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_LL_4
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LL_4 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner true true 5 cfg_5400b_H_LL_5 root2_H_LL _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LL_5
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_LL_5
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LL_5 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner true true 6 cfg_5400b_H_LL_6 root2_H_LL _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LL_6
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_LL_6
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LL_6 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
  exact rm2_5400b_hfin y1 y2 y3 y4 y5 y6 true true
    (ox_wing_collapse_7corners_pt_d2 cfg root_QH_L_merged_d2_lo hrootB rfl ⟨rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl⟩ hd2 hmem hcor)

private theorem rm2_5400b_H_HL (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1y : ¬ y1 ≤ (2.52 : ℝ)) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 * hminus ≤ y4) (h4y : y4 ≤ (2.52 : ℝ))
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    (0.0017 : ℝ) < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 := by
  have hmn := Kepler.NliBanks17.nb17_two_hminus_bounds
  have hp : hplus = (1.3254 : ℝ) := rfl
  let cfg : OxDebtCfg := ⟨true, false, vec6 false true true true true true, dZero, dZero, dZero,
    cC54⟩
  have hrootB : checkDerivRootB cfg root_QH_H_merged_d2_lo = true :=
    rootB_of_d2 rfl Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_Tree.hrootB
  have hd2 : ∀ x, (tBox root_QH_H_merged_d2_lo).mem x → 0 < oxD2WingTarget cfg x := fun x hx =>
    oxD2WingTarget_pos_of_endpoints (cfgLo := cfgH_HL_d2_lo) (cfgHi := cfgH_HL_d2_hi) rfl rfl rfl
      rfl
      (by dsimp [cfgH_HL_d2_lo, cfg, dZero]; simp only [qrVal_eq_div]; norm_num)
      (by dsimp [cfgH_HL_d2_hi, cfg, dZero]; simp only [qrVal_eq_div]; norm_num)
      (d2_H_HL_lo x hx) (d2_H_HL_hi x hx)
  have hmem : (tBox root_QH_H_merged_d2_lo).mem (vec6 y1 y2 y3 y4 y5 y6) :=
    tBox_mem_wing4 rfl rfl rfl rfl rfl rfl rfl rfl
      (by dsimp [root_QH_H_merged_d2_lo, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith
        [hp])
      ⟨h2l, h2h⟩ ⟨h3l, h3h⟩
      (by dsimp [root_QH_H_merged_d2_lo, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith
        [hmn.1])
      ⟨h5l, h5h⟩ ⟨h6l, h6h⟩
  have hcor : ∀ k : Fin 7, 0 < oxGenFCfg cfg (cornerVec6 k y1 y4) := by
    have h1l' : (qrToQ (root2_H_HL.lo 0) : ℝ) ≤ y1 := by dsimp [root2_H_HL, vec2]; rw
      [qrToQ_eq_div]; linarith
    have h1h' : y1 ≤ (qrToQ (root2_H_HL.hi 0) : ℝ) := by dsimp [root2_H_HL, vec2]; rw
      [qrToQ_eq_div]; linarith [hp]
    have h4l' : (qrToQ (root2_H_HL.lo 1) : ℝ) ≤ y4 := by dsimp [root2_H_HL, vec2]; rw
      [qrToQ_eq_div]; linarith [hmn.1]
    have h4h' : y4 ≤ (qrToQ (root2_H_HL.hi 1) : ℝ) := by dsimp [root2_H_HL, vec2]; rw
      [qrToQ_eq_div]; linarith
    intro k; fin_cases k
    · exact rm2_5400b_corner false true 0 cfg_5400b_H_HL_0 root2_H_HL _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HL_0
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_HL_0
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HL_0 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner false true 1 cfg_5400b_H_HL_1 root2_H_HL _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HL_1
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_HL_1
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HL_1 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner false true 2 cfg_5400b_H_HL_2 root2_H_HL _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HL_2
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_HL_2
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HL_2 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner false true 3 cfg_5400b_H_HL_3 root2_H_HL _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HL_3
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_HL_3
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HL_3 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner false true 4 cfg_5400b_H_HL_4 root2_H_HL _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HL_4
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_HL_4
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HL_4 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner false true 5 cfg_5400b_H_HL_5 root2_H_HL _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HL_5
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_HL_5
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HL_5 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner false true 6 cfg_5400b_H_HL_6 root2_H_HL _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HL_6
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_HL_6
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HL_6 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
  exact rm2_5400b_hfin y1 y2 y3 y4 y5 y6 false true
    (ox_wing_collapse_7corners_pt_d2 cfg root_QH_H_merged_d2_lo hrootB rfl ⟨rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl⟩ hd2 hmem hcor)

private theorem rm2_5400b_H_LH (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1y : y1 ≤ (2.52 : ℝ))
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4y : ¬ y4 ≤ (2.52 : ℝ)) (h4h : y4 ≤ 2 * hplus)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    (0.0017 : ℝ) < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 := by
  have hmn := Kepler.NliBanks17.nb17_two_hminus_bounds
  have hp : hplus = (1.3254 : ℝ) := rfl
  let cfg : OxDebtCfg := ⟨true, false, vec6 true true true false true true, dZero, dZero, dZero,
    cC54⟩
  have hrootB : checkDerivRootB cfg root_H_LH_B0 = true :=
    rootB_of_d2 rfl Kepler.Nli.Masters.Shards.RM2_Wing_H_LH_B0_Tree.hrootB
  have hd2 : ∀ x, (tBox root_H_LH_B0).mem x → 0 < oxD2WingTarget cfg x := fun x hx => by
    rw [oxD2WingTarget_congr (cfg1 := cfg) (cfg2 := cfg_H_LH_B0) rfl rfl rfl]
    exact d2_H_LH_B0 x hx
  have hmem : (tBox root_H_LH_B0).mem (vec6 y1 y2 y3 y4 y5 y6) :=
    tBox_mem_wing4 rfl rfl rfl rfl rfl rfl rfl rfl
      (by dsimp [root_H_LH_B0, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith [hmn.1])
      ⟨h2l, h2h⟩ ⟨h3l, h3h⟩
      (by dsimp [root_H_LH_B0, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith [hp])
      ⟨h5l, h5h⟩ ⟨h6l, h6h⟩
  have hcor : ∀ k : Fin 7, 0 < oxGenFCfg cfg (cornerVec6 k y1 y4) := by
    have h1l' : (qrToQ (root2_H_LH_neg.lo 0) : ℝ) ≤ y1 := by dsimp [root2_H_LH_neg, vec2]; rw
      [qrToQ_eq_div]; linarith [hmn.1]
    have h1h' : y1 ≤ (qrToQ (root2_H_LH_neg.hi 0) : ℝ) := by dsimp [root2_H_LH_neg, vec2]; rw
      [qrToQ_eq_div]; linarith
    have h4l' : (qrToQ (root2_H_LH_neg.lo 1) : ℝ) ≤ y4 := by dsimp [root2_H_LH_neg, vec2]; rw
      [qrToQ_eq_div]; linarith
    have h4h' : y4 ≤ (qrToQ (root2_H_LH_neg.hi 1) : ℝ) := by dsimp [root2_H_LH_neg, vec2]; rw
      [qrToQ_eq_div]; linarith [hp]
    intro k; fin_cases k
    · exact rm2_5400b_corner true false 0 cfg_5400b_H_LH_0 root2_H_LH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LH_0
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_LH_0
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LH_0 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner true false 1 cfg_5400b_H_LH_1 root2_H_LH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LH_1
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_LH_1
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LH_1 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner true false 2 cfg_5400b_H_LH_2 root2_H_LH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LH_2
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_LH_2
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LH_2 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner true false 3 cfg_5400b_H_LH_3 root2_H_LH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LH_3
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_LH_3
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LH_3 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner true false 4 cfg_5400b_H_LH_4 root2_H_LH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LH_4
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_LH_4
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LH_4 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner true false 5 cfg_5400b_H_LH_5 root2_H_LH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LH_5
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_LH_5
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LH_5 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner true false 6 cfg_5400b_H_LH_6 root2_H_LH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LH_6
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_LH_6
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LH_6 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
  exact rm2_5400b_hfin y1 y2 y3 y4 y5 y6 true false
    (ox_wing_collapse_7corners_pt_d2 cfg root_H_LH_B0 hrootB rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl,
      rfl, rfl⟩ hd2 hmem hcor)

private theorem rm2_5400b_H_HH (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1y : ¬ y1 ≤ (2.52 : ℝ)) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4y : ¬ y4 ≤ (2.52 : ℝ)) (h4h : y4 ≤ 2 * hplus)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    (0.0017 : ℝ) < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 := by
  have hp : hplus = (1.3254 : ℝ) := rfl
  let cfg : OxDebtCfg := ⟨true, false, vec6 false true true false true true, dZero, dZero, dZero,
    cC54⟩
  have hrootB : checkDerivRootB cfg root_H_HH_B0 = true :=
    rootB_of_d2 rfl Kepler.Nli.Masters.Shards.RM2_Wing_H_HH_B0_Tree.hrootB
  have hd2 : ∀ x, (tBox root_H_HH_B0).mem x → 0 < oxD2WingTarget cfg x := fun x hx => by
    rw [oxD2WingTarget_congr (cfg1 := cfg) (cfg2 := cfg_H_HH_B0) rfl rfl rfl]
    exact d2_H_HH_B0 x hx
  have hmem : (tBox root_H_HH_B0).mem (vec6 y1 y2 y3 y4 y5 y6) :=
    tBox_mem_wing4 rfl rfl rfl rfl rfl rfl rfl rfl
      (by dsimp [root_H_HH_B0, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith [hp])
      ⟨h2l, h2h⟩ ⟨h3l, h3h⟩
      (by dsimp [root_H_HH_B0, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith [hp])
      ⟨h5l, h5h⟩ ⟨h6l, h6h⟩
  have hcor : ∀ k : Fin 7, 0 < oxGenFCfg cfg (cornerVec6 k y1 y4) := by
    have h1l' : (qrToQ (root2_H_HH_neg.lo 0) : ℝ) ≤ y1 := by dsimp [root2_H_HH_neg, vec2]; rw
      [qrToQ_eq_div]; linarith
    have h1h' : y1 ≤ (qrToQ (root2_H_HH_neg.hi 0) : ℝ) := by dsimp [root2_H_HH_neg, vec2]; rw
      [qrToQ_eq_div]; linarith [hp]
    have h4l' : (qrToQ (root2_H_HH_neg.lo 1) : ℝ) ≤ y4 := by dsimp [root2_H_HH_neg, vec2]; rw
      [qrToQ_eq_div]; linarith
    have h4h' : y4 ≤ (qrToQ (root2_H_HH_neg.hi 1) : ℝ) := by dsimp [root2_H_HH_neg, vec2]; rw
      [qrToQ_eq_div]; linarith [hp]
    intro k; fin_cases k
    · exact rm2_5400b_corner false false 0 cfg_5400b_H_HH_0 root2_H_HH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HH_0
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_HH_0
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HH_0 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner false false 1 cfg_5400b_H_HH_1 root2_H_HH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HH_1
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_HH_1
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HH_1 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner false false 2 cfg_5400b_H_HH_2 root2_H_HH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HH_2
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_HH_2
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HH_2 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner false false 3 cfg_5400b_H_HH_3 root2_H_HH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HH_3
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_HH_3
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HH_3 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner false false 4 cfg_5400b_H_HH_4 root2_H_HH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HH_4
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_HH_4
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HH_4 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner false false 5 cfg_5400b_H_HH_5 root2_H_HH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HH_5
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_HH_5
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HH_5 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
    · exact rm2_5400b_corner false false 6 cfg_5400b_H_HH_6 root2_H_HH_neg _ _
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HH_6
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hbatches_5400b_H_HH_6
      Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HH_6 rfl rfl rfl rfl rfl rfl rfl y1 y4
      h1l' h1h' h4l' h4h'
  exact rm2_5400b_hfin y1 y2 y3 y4 y5 y6 false false
    (ox_wing_collapse_7corners_pt_d2 cfg root_H_HH_B0 hrootB rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl,
      rfl, rfl⟩ hd2 hmem hcor)

private theorem rm2_5400b_crit_gamma4 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 * hminus ≤ y4) (h4h : y4 ≤ 2 * hplus)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    (0.0017 : ℝ) < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 := by
  by_cases hy4 : y4 ≤ (2.52 : ℝ)
  · by_cases hy1 : y1 ≤ (2.52 : ℝ)
    · exact rm2_5400b_H_LL y1 y2 y3 y4 y5 y6 h1l hy1 h2l h2h h3l h3h h4l hy4 h5l h5h h6l h6h
    · exact rm2_5400b_H_HL y1 y2 y3 y4 y5 y6 hy1 h1h h2l h2h h3l h3h h4l hy4 h5l h5h h6l h6h
  · by_cases hy1 : y1 ≤ (2.52 : ℝ)
    · exact rm2_5400b_H_LH y1 y2 y3 y4 y5 y6 h1l hy1 h2l h2h h3l h3h hy4 h4h h5l h5h h6l h6h
    · exact rm2_5400b_H_HH y1 y2 y3 y4 y5 y6 hy1 h1h h2l h2h h3l h3h hy4 h4h h5l h5h h6l h6h

private theorem g3f_sym26 (y1 y2 y6 : ℝ) :
    gamma3f y1 y6 y2 (Real.sqrt 2) lmfun = gamma3f y1 y2 y6 (Real.sqrt 2) lmfun := by
  have hdih_sw : ∀ a b c d e f : ℝ, dihY a b c d e f = dihY a c b d f e := by
    intro a b c d e f; unfold dihY dihXf
    have ha : deltaX (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX (a*a) (c*c) (b*b) (d*d) (f*f)
      (e*e) := by unfold deltaX; ring
    have hb : deltaX4 (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX4 (a*a) (c*c) (b*b) (d*d) (f*f)
      (e*e) := by unfold deltaX4; ring
    rw [ha, hb]
  have hdih_rev : ∀ a b c d e f : ℝ, dihY a b c d e f = dihY a f e d c b := by
    intro a b c d e f; unfold dihY dihXf
    have ha : deltaX (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX (a*a) (f*f) (e*e) (d*d) (c*c)
      (b*b) := by unfold deltaX; ring
    have hb : deltaX4 (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX4 (a*a) (f*f) (e*e) (d*d) (c*c)
      (b*b) := by unfold deltaX4; ring
    rw [ha, hb]
  unfold gamma3f vol3r vol3f solY volY volXf
  have hD1 : deltaX (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt
    2) (y1*y1) (y6*y6) (y2*y2) =
      deltaX (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2)
        (y1*y1) (y2*y2) (y6*y6) := by
    unfold deltaX; ring
  rw [hD1,
      hdih_rev y1 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y2,
      hdih_rev y6 (Real.sqrt 2) y1 (Real.sqrt 2) y2 (Real.sqrt 2),
      hdih_sw (Real.sqrt 2) y1 y6 y2 (Real.sqrt 2) (Real.sqrt 2),
      hdih_rev y6 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y1,
      hdih_rev y2 (Real.sqrt 2) y6 (Real.sqrt 2) y1 (Real.sqrt 2),
      hdih_sw (Real.sqrt 2) y6 y2 y1 (Real.sqrt 2) (Real.sqrt 2),
      hdih_rev y2 y1 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6,
      hdih_rev y1 (Real.sqrt 2) y2 (Real.sqrt 2) y6 (Real.sqrt 2),
      hdih_sw (Real.sqrt 2) y2 y1 y6 (Real.sqrt 2) (Real.sqrt 2)]
  ring

private theorem eta_y_sym26 (y1 y2 y6 : ℝ) : eta_y y1 y6 y2 = eta_y y1 y2 y6 := by
  unfold eta_y etaY etaX
  have h1 : y1 * y1 * (y6 * y6) * (y2 * y2) = y1 * y1 * (y2 * y2) * (y6 * y6) := by ring
  have h2 : upsX (y1 * y1) (y6 * y6) (y2 * y2) = upsX (y1 * y1) (y2 * y2) (y6 * y6) := by unfold
    upsX; ring
  rw [h1, h2]

private theorem rm2_g3f_del (z : Fin 6 → ℝ)
    (h0 : (24635 / 10000 : ℝ) ≤ z 0 ∧ z 0 ≤ 6627 / 2500)
    (h1 : (2 : ℝ) ≤ z 1 ∧ z 1 ≤ 246352 / 100000)
    (h5 : (2 : ℝ) ≤ z 5 ∧ z 5 ≤ 246352 / 100000)
    (h2 : z 2 = 2) (h3 : z 3 = 2) (h4 : z 4 = 2) :
    0 < yOfX deltaX (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := by
  rw [h2, h3, h4]; unfold yOfX deltaX
  set a := z 0 * z 0; set b := z 1 * z 1; set c := z 5 * z 5
  have ha : (6 : ℝ) ≤ a ∧ a ≤ 7.05 := ⟨by nlinarith, by nlinarith⟩
  have hb : (4 : ℝ) ≤ b ∧ b ≤ 6.07 := ⟨by nlinarith, by nlinarith⟩
  have hc : (4 : ℝ) ≤ c ∧ c ≤ 6.07 := ⟨by nlinarith, by nlinarith⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr hb.1),
             mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hc.1),
             mul_nonneg (sub_nonneg.mpr hc.1) (sub_nonneg.mpr ha.1),
             sq_nonneg (b - c), sq_nonneg (a - 6.5)]

private theorem rm2_g3f_del3_act (z : Fin 6 → ℝ)
    (h0 : (24635 / 10000 : ℝ) ≤ z 0 ∧ z 0 ≤ 6627 / 2500)
    (h1 : (2 : ℝ) ≤ z 1 ∧ z 1 ≤ 246352 / 100000)
    (h5 : (2 : ℝ) ≤ z 5 ∧ z 5 ≤ 246352 / 100000)
    (hact : Kepler.Nli.Engines.RestCompact.RestTreeActive [.eta126Gt] [(⟨5, by decide⟩, ⟨1, by
      decide⟩)] z) :
    0 < deltaX 2 2 2 (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) := by
  have hnot_eta : ¬ Kepler.Nli.Engines.RestCompact.cornerGuardProp .eta126Gt z :=
    fun hc => hact.1 .eta126Gt (List.mem_singleton_self _) hc
  have hups_z : 0 < upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) :=
    upsX_pos_of_Icc_4_8 (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
      (by nlinarith)
  unfold Kepler.Nli.Engines.RestCompact.cornerGuardProp eta_y etaY etaX at hnot_eta
  dsimp only at hnot_eta
  rw [Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    (mul_self_nonneg _)) hups_z.le), gt_iff_lt, lt_div_iff₀ hups_z] at hnot_eta
  push Not at hnot_eta
  have hid : deltaX 2 2 2 (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) =
      2 * upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) - z 0 * z 0 * (z 1 * z 1) * (z 5 * z 5) := by
    unfold deltaX upsX; ring
  rw [hid]; norm_num at hnot_eta; linarith

private theorem rm2_g3f_target_eq_total (lm1 : Bool) (z : Fin 6 → ℝ)
    (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz5 : 0 < z 5)
    (hd : 0 < deltaX 2 2 2 (z 0 * z 0) (z 1 * z 1) (z 5 * z 5)) :
    Kepler.Nli.Engines.RestCompact.gamma3fTarget lm1 (qrToQ ⟨0, 0⟩ : ℝ) (qrToQ ⟨(-9 : Int), 999⟩ :
      ℝ) z =
      gamma3fTotal lm1 (-(9 / 1000 : ℝ)) z := by
  have hr : (1 / 2 : ℝ) * Real.sqrt 8 = Real.sqrt 2 := by
    have h8 : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
    rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  have hr2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hrpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hdsym : ∀ a b c d e f : ℝ,
      deltaX (a * a) (b * b) (c * c) (d * d) (e * e) (f * f) =
        deltaX 2 2 2 (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) →
      0 < a →
      dihY a b c d e f = Real.pi / 2 + Real.arctan
        (-(deltaX4 (a * a) (b * b) (c * c) (d * d) (e * e) (f * f)) *
          (a * (2 * Real.sqrt (deltaX 2 2 2 (z 0 * z 0) (z 1 * z 1) (z 5 * z 5))))⁻¹) := by
    intro a b c d e f hdeq ha
    rw [dihY_eq_pi2_add_arctan ha (by unfold deltaY; rwa [hdeq])]
    unfold deltaY; rw [hdeq]
  have hd0 := hdsym (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (z 0) (z 1) (z 5)
    (by rw [hr2]) hrpos
  have hd1 := hdsym (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (z 1) (z 5) (z 0)
    (by rw [hr2]; unfold deltaX; ring) hrpos
  have hd2 := hdsym (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (z 5) (z 0) (z 1)
    (by rw [hr2]; unfold deltaX; ring) hrpos
  have hd3 := hdsym (z 0) (Real.sqrt 2) (z 1) (Real.sqrt 2) (z 5) (Real.sqrt 2)
    (by rw [hr2]; unfold deltaX; ring) hz0
  have hd4 := hdsym (z 1) (Real.sqrt 2) (z 5) (Real.sqrt 2) (z 0) (Real.sqrt 2)
    (by rw [hr2]; unfold deltaX; ring) hz1
  have hd5 := hdsym (z 5) (Real.sqrt 2) (z 1) (Real.sqrt 2) (z 0) (Real.sqrt 2)
    (by rw [hr2]; unfold deltaX; ring) hz5
  unfold Kepler.Nli.Engines.RestCompact.gamma3fTarget gamma3fTotal
  dsimp only
  rw [hd0, hd1, hd2, hd3, hd4, hd5]
  simp only [restDihPerm, vec6, Fin.isValue, hr, hr2]
  rw [show (qrToQ ⟨0, 0⟩ : ℝ) = 0 by norm_num [qrToQ_def],
      show (qrToQ ⟨(-9 : Int), 999⟩ : ℝ) = -(9 / 1000 : ℝ) by norm_num [qrToQ_def]]
  unfold gchi0R gchi1R
  have hlin : ∀ (s a0 a1 a2 a3 a4 a5 : ℝ),
      s * (1 / 12) + 8 * mm1 * (3 / 4) +
        ((Real.pi / 2 + a0) + (Real.pi / 2 + a1) + (Real.pi / 2 + a2)) * (4 * mm1 / Real.pi * (-1 /
          2)) +
        (Real.pi / 2 + a3) * ((if lm1 then -(4 * mm1 / Real.pi - 504 * (mm2 / Real.pi) / 13 + z 0 *
          (200 * (mm2 / Real.pi) / 13)) else -(4 * mm1 / Real.pi)) - 0) +
        (Real.pi / 2 + a4) * -(4 * mm1 / Real.pi - 504 * (mm2 / Real.pi) / 13 + z 1 * (200 * (mm2 /
          Real.pi) / 13)) +
        (Real.pi / 2 + a5) * -(4 * mm1 / Real.pi - 504 * (mm2 / Real.pi) / 13 + z 5 * (200 * (mm2 /
          Real.pi) / 13)) +
        -(9 / 1000) =
      s * (1 / 12) -
        (1 / 2 * (4 * mm1 / Real.pi) * (2 * ((Real.pi / 2 + a3) + (Real.pi / 2 + a4) + (Real.pi / 2
          + a5)) + ((Real.pi / 2 + a0) + (Real.pi / 2 + a1) + (Real.pi / 2 + a2)) - 3 * Real.pi) -
          8 * mm2 / Real.pi * (if lm1 then (63 / 13 - 25 / 13 * z 0) * (Real.pi / 2 + a3) + ((63 /
            13 - 25 / 13 * z 1) * (Real.pi / 2 + a4) + (63 / 13 - 25 / 13 * z 5) * (Real.pi / 2 +
            a5))
                              else (63 / 13 - 25 / 13 * z 1) * (Real.pi / 2 + a4) + (63 / 13 - 25 /
                                13 * z 5) * (Real.pi / 2 + a5))) +
        -(9 / 1000) := by
    intro s a0 a1 a2 a3 a4 a5
    cases lm1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; field_simp [hpi]; ring)
  exact hlin _ _ _ _ _ _ _

private theorem rm2_5400b_g3f_ord (y1 y2 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus)
    (hord : y2 ≤ y6) :
    (0.009 : ℝ) < gamma3f y1 y2 y6 (Real.sqrt 2) lmfun ∨ eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2 := by
  have hmn := Kepler.NliBanks17.nb17_two_hminus_bounds
  have hp : hplus = (1.3254 : ℝ) := rfl
  norm_num at hmn hp
  let x : Fin 6 → ℝ := vec6 y1 y2 2 2 2 y6
  have hups : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) :=
    upsX_pos_of_Icc_4_8 (by nlinarith [hmn.1]) (by nlinarith [hp]) (by nlinarith) (by nlinarith
      [hmn.2]) (by nlinarith) (by nlinarith [hmn.2])
  have heta_iff : 0 < eta126GtTarget x → eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2 := by
    intro h
    unfold eta126GtTarget at h; dsimp [x, vec6] at h
    unfold eta_y etaY etaX
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
      (mul_self_nonneg _)) (le_of_lt hups)), gt_iff_lt, lt_div_iff₀ hups]
    norm_num at h ⊢; linarith
  have hfinish : ∀ (lm1 : Bool),
      (if lm1 then y1 ≤ 2 * h0 else 2 * h0 ≤ y1) →
      (0 < eta126GtTarget x ∨ 0 < gamma3fTotal lm1 (-(9 / 1000 : ℝ)) x) →
      (0.009 : ℝ) < gamma3f y1 y2 y6 (Real.sqrt 2) lmfun ∨ eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2 := by
    intro lm1 hlm1 hdisj
    rcases hdisj with he | hg
    · exact Or.inr (heta_iff he)
    · by_cases he2 : eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2
      · exact Or.inr he2
      · left
        have hle_eta : y1 * y1 * (y2 * y2) * (y6 * y6) ≤ (4489 / 2500 : ℝ) * upsX (y1 * y1) (y2 *
          y2) (y6 * y6) := by
          by_contra hlt; push Not at hlt
          exact he2 (heta_iff (by unfold eta126GtTarget; dsimp [x, vec6]; linarith))
        have hd_pos : 0 < deltaX 2 2 2 (y1 * y1) (y2 * y2) (y6 * y6) := by
          have hid : deltaX 2 2 2 (y1 * y1) (y2 * y2) (y6 * y6) =
              2 * upsX (y1 * y1) (y2 * y2) (y6 * y6) - y1 * y1 * (y2 * y2) * (y6 * y6) := by
            unfold deltaX upsX; ring
          rw [hid]; linarith
        have htot := gamma3fTotal_eq_gamma3f lm1 (-(9 / 1000 : ℝ)) x
          (by dsimp [x, vec6]; linarith [hmn.1]) (by dsimp [x, vec6]; linarith) (by dsimp [x, vec6];
            linarith)
          (by simpa [x, vec6] using hlm1) (by dsimp [x, vec6]; norm_num [h0]; linarith [hmn.2])
          (by dsimp [x, vec6]; norm_num [h0]; linarith [hmn.2]) (by simpa [x, vec6] using hd_pos)
        rw [htot] at hg; dsimp [x, vec6] at hg; linarith
  have hsym_inv : ∀ (lm1 : Bool),
      Kepler.Nli.Engines.RestCompact.SymInvariant .id
        (Kepler.Nli.Engines.RestCompact.RestTreeGoal
          [Kepler.Nli.Engines.RestCompact.gamma3fTarget lm1 (qrToQ ⟨0, 0⟩ : ℝ) (qrToQ ⟨(-9 : Int),
            999⟩ : ℝ)]
          [.eta126Gt] [(⟨5, by decide⟩, ⟨1, by decide⟩)]) :=
    fun _ => by trivial
  have hsq8 : ∀ v : ℝ, v ≤ 6627 / 2500 → v ≤ Real.sqrt 8 := fun v hv =>
    le_trans hv (by have h := Real.sqrt_le_sqrt (show (6627 / 2500 : ℝ) ^ 2 ≤ 8 by norm_num); rwa
      [Real.sqrt_sq (by norm_num)] at h)
  by_cases hy1 : y1 ≤ 63 / 25
  · have hL_rng : ∀ z, (tBox rm2_5400b_g3f_L_box).mem z →
        ((24635 / 10000 : ℝ) ≤ z 0 ∧ z 0 ≤ 6627 / 2500) ∧
        ((2 : ℝ) ≤ z 1 ∧ z 1 ≤ 246352 / 100000) ∧
        ((2 : ℝ) ≤ z 5 ∧ z 5 ≤ 246352 / 100000) := fun z hz =>
      ⟨by have h := hz 0; change (qrToQ (rm2_5400b_g3f_L_box.lo 0) : ℝ) ≤ z 0 ∧ z 0 ≤ (qrToQ
        (rm2_5400b_g3f_L_box.hi 0) : ℝ) at h; simp only [rm2_5400b_g3f_L_box, vec6, qrToQ_def] at h;
        norm_num at h; exact ⟨by linarith, by linarith⟩,
       by have h := hz 1; change (qrToQ (rm2_5400b_g3f_L_box.lo 1) : ℝ) ≤ z 1 ∧ z 1 ≤ (qrToQ
         (rm2_5400b_g3f_L_box.hi 1) : ℝ) at h; simp only [rm2_5400b_g3f_L_box, vec6, qrToQ_def] at
         h; norm_num at h; exact ⟨by linarith, by linarith⟩,
       by have h := hz 5; change (qrToQ (rm2_5400b_g3f_L_box.lo 5) : ℝ) ≤ z 5 ∧ z 5 ≤ (qrToQ
         (rm2_5400b_g3f_L_box.hi 5) : ℝ) at h; simp only [rm2_5400b_g3f_L_box, vec6, qrToQ_def] at
         h; norm_num at h; exact ⟨by linarith, by linarith⟩⟩
    have hcond : ∀ z, (tBox rm2_5400b_g3f_L_box).mem z → 0 < z 0 ∧ 0 < z 1 ∧ 0 < z 5 :=
      fun z hz => by obtain ⟨h0, h1, h5⟩ := hL_rng z hz; exact ⟨by linarith, by linarith, by
        linarith⟩
    have hsound := Kepler.Nli.Engines.RestCompact.gamma3f_tree_sound_g3analytic
      true ⟨0, 0⟩ ⟨(-9 : Int), 999⟩ [.eta126Gt] [(⟨5, by decide⟩, ⟨1, by decide⟩)] .id
      rm2_5400b_g3f_L_box rm2_5400b_g3f_L_tree rm2_5400b_g3f_L_ok
      (fun _ => ⟨by simp [rm2_5400b_g3f_L_box, vec6, qrVal]; norm_num,
                 fun i => by fin_cases i <;> (simp only [rm2_5400b_g3f_L_box, vec6, qrVal];
                   norm_num)⟩)
      hcond
      (fun z hz hact => let ⟨h0, h1, h5⟩ := hL_rng z hz; rm2_g3f_del3_act z h0 h1 h5 hact)
      (hsym_inv true)
    have hxmem : (tBox rm2_5400b_g3f_L_box).mem x := by
      intro i; fin_cases i
      · change (qrToQ (rm2_5400b_g3f_L_box.lo 0) : ℝ) ≤ y1 ∧ y1 ≤ (qrToQ (rm2_5400b_g3f_L_box.hi 0)
        : ℝ); simp only [rm2_5400b_g3f_L_box, vec6, qrToQ_def]; norm_num; exact ⟨by linarith
        [hmn.1], by linarith⟩
      · change (qrToQ (rm2_5400b_g3f_L_box.lo 1) : ℝ) ≤ y2 ∧ y2 ≤ (qrToQ (rm2_5400b_g3f_L_box.hi 1)
        : ℝ); simp only [rm2_5400b_g3f_L_box, vec6, qrToQ_def]; norm_num; exact ⟨by linarith, by
        linarith [hmn.2]⟩
      · change (qrToQ (rm2_5400b_g3f_L_box.lo 2) : ℝ) ≤ 2 ∧ 2 ≤ (qrToQ (rm2_5400b_g3f_L_box.hi 2) :
        ℝ); simp only [rm2_5400b_g3f_L_box, vec6, qrToQ_def]; norm_num
      · change (qrToQ (rm2_5400b_g3f_L_box.lo 3) : ℝ) ≤ 2 ∧ 2 ≤ (qrToQ (rm2_5400b_g3f_L_box.hi 3) :
        ℝ); simp only [rm2_5400b_g3f_L_box, vec6, qrToQ_def]; norm_num
      · change (qrToQ (rm2_5400b_g3f_L_box.lo 4) : ℝ) ≤ 2 ∧ 2 ≤ (qrToQ (rm2_5400b_g3f_L_box.hi 4) :
        ℝ); simp only [rm2_5400b_g3f_L_box, vec6, qrToQ_def]; norm_num
      · change (qrToQ (rm2_5400b_g3f_L_box.lo 5) : ℝ) ≤ y6 ∧ y6 ≤ (qrToQ (rm2_5400b_g3f_L_box.hi 5)
        : ℝ); simp only [rm2_5400b_g3f_L_box, vec6, qrToQ_def]; norm_num; exact ⟨by linarith, by
        linarith [hmn.2]⟩
    have hcdom : Kepler.Nli.Engines.RestCompact.RestCornerDom x :=
      ⟨by dsimp [x, vec6]; linarith [hmn.1], by dsimp [x, vec6]; linarith,
       fun i => by fin_cases i <;> (dsimp [x, vec6]; exact ⟨by linarith [hmn.1], hsq8 _ (by linarith
         [hmn.2])⟩),
       rm2_g3f_del x ⟨by dsimp [x, vec6]; linarith [hmn.1], by dsimp [x, vec6]; linarith⟩
         ⟨by dsimp [x, vec6]; linarith, by dsimp [x, vec6]; linarith [hmn.2]⟩
         ⟨by dsimp [x, vec6]; linarith, by dsimp [x, vec6]; linarith [hmn.2]⟩ rfl rfl rfl⟩
    have hres := hsound x hxmem (fun _ => hcdom)
    by_cases he2 : eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2
    · exact Or.inr he2
    · apply hfinish true (by norm_num [h0]; linarith)
      rcases hres with ⟨F, hFmem, hFpos⟩ | ⟨cg, hcg, hcgP⟩ | ⟨p, hp, hlt⟩
      · right; simp only [List.mem_singleton] at hFmem; subst hFmem
        have hd_pos : 0 < deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) :=
          rm2_g3f_del3_act x ⟨by dsimp [x, vec6]; linarith [hmn.1], by dsimp [x, vec6]; linarith⟩
            ⟨by dsimp [x, vec6]; linarith, by dsimp [x, vec6]; linarith [hmn.2]⟩
            ⟨by dsimp [x, vec6]; linarith, by dsimp [x, vec6]; linarith [hmn.2]⟩
            ⟨fun cg hcg hc => by simp only [List.mem_singleton] at hcg; subst hcg; exact he2 hc,
             fun p hp hlt => by simp only [List.mem_singleton] at hp; subst hp; dsimp [x, vec6] at
               hlt; linarith⟩
        rwa [rm2_g3f_target_eq_total true x (hcond x hxmem).1 (hcond x hxmem).2.1 (hcond x
          hxmem).2.2 hd_pos] at hFpos
      · simp only [List.mem_singleton] at hcg; subst hcg; exact absurd hcgP he2
      · simp only [List.mem_singleton] at hp; subst hp; dsimp [x, vec6] at hlt; linarith
  · have hH_rng : ∀ z, (tBox rm2_5400b_g3f_H_box).mem z →
        ((24635 / 10000 : ℝ) ≤ z 0 ∧ z 0 ≤ 6627 / 2500) ∧
        ((2 : ℝ) ≤ z 1 ∧ z 1 ≤ 246352 / 100000) ∧
        ((2 : ℝ) ≤ z 5 ∧ z 5 ≤ 246352 / 100000) := fun z hz =>
      ⟨by have h := hz 0; change (qrToQ (rm2_5400b_g3f_H_box.lo 0) : ℝ) ≤ z 0 ∧ z 0 ≤ (qrToQ
        (rm2_5400b_g3f_H_box.hi 0) : ℝ) at h; simp only [rm2_5400b_g3f_H_box, vec6, qrToQ_def] at h;
        norm_num at h; exact ⟨by linarith, by linarith⟩,
       by have h := hz 1; change (qrToQ (rm2_5400b_g3f_H_box.lo 1) : ℝ) ≤ z 1 ∧ z 1 ≤ (qrToQ
         (rm2_5400b_g3f_H_box.hi 1) : ℝ) at h; simp only [rm2_5400b_g3f_H_box, vec6, qrToQ_def] at
         h; norm_num at h; exact ⟨by linarith, by linarith⟩,
       by have h := hz 5; change (qrToQ (rm2_5400b_g3f_H_box.lo 5) : ℝ) ≤ z 5 ∧ z 5 ≤ (qrToQ
         (rm2_5400b_g3f_H_box.hi 5) : ℝ) at h; simp only [rm2_5400b_g3f_H_box, vec6, qrToQ_def] at
         h; norm_num at h; exact ⟨by linarith, by linarith⟩⟩
    have hcond : ∀ z, (tBox rm2_5400b_g3f_H_box).mem z → 0 < z 0 ∧ 0 < z 1 ∧ 0 < z 5 :=
      fun z hz => by obtain ⟨h0, h1, h5⟩ := hH_rng z hz; exact ⟨by linarith, by linarith, by
        linarith⟩
    have hsound := Kepler.Nli.Engines.RestCompact.gamma3f_tree_sound_g3analytic
      false ⟨0, 0⟩ ⟨(-9 : Int), 999⟩ [.eta126Gt] [(⟨5, by decide⟩, ⟨1, by decide⟩)] .id
      rm2_5400b_g3f_H_box rm2_5400b_g3f_H_tree rm2_5400b_g3f_H_ok
      (fun _ => ⟨by simp [rm2_5400b_g3f_H_box, vec6, qrVal]; norm_num,
                 fun i => by fin_cases i <;> (simp only [rm2_5400b_g3f_H_box, vec6, qrVal];
                   norm_num)⟩)
      hcond
      (fun z hz hact => let ⟨h0, h1, h5⟩ := hH_rng z hz; rm2_g3f_del3_act z h0 h1 h5 hact)
      (hsym_inv false)
    have hxmem : (tBox rm2_5400b_g3f_H_box).mem x := by
      intro i; fin_cases i
      · change (qrToQ (rm2_5400b_g3f_H_box.lo 0) : ℝ) ≤ y1 ∧ y1 ≤ (qrToQ (rm2_5400b_g3f_H_box.hi 0)
        : ℝ); simp only [rm2_5400b_g3f_H_box, vec6, qrToQ_def]; norm_num; exact ⟨by linarith
        [hmn.1], by linarith [hp]⟩
      · change (qrToQ (rm2_5400b_g3f_H_box.lo 1) : ℝ) ≤ y2 ∧ y2 ≤ (qrToQ (rm2_5400b_g3f_H_box.hi 1)
        : ℝ); simp only [rm2_5400b_g3f_H_box, vec6, qrToQ_def]; norm_num; exact ⟨by linarith, by
        linarith [hmn.2]⟩
      · change (qrToQ (rm2_5400b_g3f_H_box.lo 2) : ℝ) ≤ 2 ∧ 2 ≤ (qrToQ (rm2_5400b_g3f_H_box.hi 2) :
        ℝ); simp only [rm2_5400b_g3f_H_box, vec6, qrToQ_def]; norm_num
      · change (qrToQ (rm2_5400b_g3f_H_box.lo 3) : ℝ) ≤ 2 ∧ 2 ≤ (qrToQ (rm2_5400b_g3f_H_box.hi 3) :
        ℝ); simp only [rm2_5400b_g3f_H_box, vec6, qrToQ_def]; norm_num
      · change (qrToQ (rm2_5400b_g3f_H_box.lo 4) : ℝ) ≤ 2 ∧ 2 ≤ (qrToQ (rm2_5400b_g3f_H_box.hi 4) :
        ℝ); simp only [rm2_5400b_g3f_H_box, vec6, qrToQ_def]; norm_num
      · change (qrToQ (rm2_5400b_g3f_H_box.lo 5) : ℝ) ≤ y6 ∧ y6 ≤ (qrToQ (rm2_5400b_g3f_H_box.hi 5)
        : ℝ); simp only [rm2_5400b_g3f_H_box, vec6, qrToQ_def]; norm_num; exact ⟨by linarith, by
        linarith [hmn.2]⟩
    have hcdom : Kepler.Nli.Engines.RestCompact.RestCornerDom x :=
      ⟨by dsimp [x, vec6]; linarith [hmn.1], by dsimp [x, vec6]; linarith [hp],
       fun i => by fin_cases i <;> (dsimp [x, vec6]; exact ⟨by linarith [hmn.1], hsq8 _ (by linarith
         [hmn.2, hp])⟩),
       rm2_g3f_del x ⟨by dsimp [x, vec6]; linarith [hmn.1], by dsimp [x, vec6]; linarith [hp]⟩
         ⟨by dsimp [x, vec6]; linarith, by dsimp [x, vec6]; linarith [hmn.2]⟩
         ⟨by dsimp [x, vec6]; linarith, by dsimp [x, vec6]; linarith [hmn.2]⟩ rfl rfl rfl⟩
    have hres := hsound x hxmem (fun _ => hcdom)
    by_cases he2 : eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2
    · exact Or.inr he2
    · apply hfinish false (by norm_num [h0]; linarith)
      rcases hres with ⟨F, hFmem, hFpos⟩ | ⟨cg, hcg, hcgP⟩ | ⟨p, hp, hlt⟩
      · right; simp only [List.mem_singleton] at hFmem; subst hFmem
        have hd_pos : 0 < deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) :=
          rm2_g3f_del3_act x ⟨by dsimp [x, vec6]; linarith [hmn.1], by dsimp [x, vec6]; linarith
            [hp]⟩
            ⟨by dsimp [x, vec6]; linarith, by dsimp [x, vec6]; linarith [hmn.2]⟩
            ⟨by dsimp [x, vec6]; linarith, by dsimp [x, vec6]; linarith [hmn.2]⟩
            ⟨fun cg hcg hc => by simp only [List.mem_singleton] at hcg; subst hcg; exact he2 hc,
             fun p hp hlt => by simp only [List.mem_singleton] at hp; subst hp; dsimp [x, vec6] at
               hlt; linarith⟩
        rwa [rm2_g3f_target_eq_total false x (hcond x hxmem).1 (hcond x hxmem).2.1 (hcond x
          hxmem).2.2 hd_pos] at hFpos
      · simp only [List.mem_singleton] at hcg; subst hcg; exact absurd hcgP he2
      · simp only [List.mem_singleton] at hp; subst hp; dsimp [x, vec6] at hlt; linarith

private theorem rm2_5400b_g3f (y1 y2 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    (0.009 : ℝ) < gamma3f y1 y2 y6 (Real.sqrt 2) lmfun ∨ eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2 := by
  by_cases hord : y2 ≤ y6
  · exact rm2_5400b_g3f_ord y1 y2 y6 h1l h1h h2l h2h h6l h6h hord
  · rcases rm2_5400b_g3f_ord y1 y6 y2 h1l h1h h6l h6h h2l h2h (le_of_not_ge hord) with h1 | h2
    · left; rw [← g3f_sym26]; exact h1
    · right; rw [← eta_y_sym26]; exact h2

/-- RM2 #2: Verbatim `Nli.lean` theorem `nliRestQITNPEA5400790175b : bank_QITNPEA5400790175b`! -/
theorem nliRestQITNPEA5400790175b_proved : bank_QITNPEA5400790175b := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  rcases rm2_5400b_g3f y1 y2 y6 h1l h1h h2l h2h h6l h6h with hg3 | heta
  · by_cases hy4 : y4 ≤ 2 * hplus
    · left
      have hg4 := rm2_5400b_crit_gamma4 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l hy4 h5l h5h
        h6l h6h
      unfold betaBumpLb; linarith
    · have hmn := Kepler.NliBanks17.nb17_two_hminus_bounds
      have hmn_le : 2 * hminus ≤ 2 * h0 := by norm_num [h0] at hmn ⊢; linarith [hmn.2]
      rcases RM5_GlfSupercrit.rm5_master y1 y2 y3 y4 y5 y6 h1l h1h h2l (by linarith)
          h3l h3h (le_of_not_ge hy4) h4h h5l h5h h6l h6h with hg4 | hrad
      · left; unfold betaBumpLb; linarith
      · right; left; exact hrad
  · right; right; exact heta

end Kepler.Nli.Masters.RM2_RestHQB0
