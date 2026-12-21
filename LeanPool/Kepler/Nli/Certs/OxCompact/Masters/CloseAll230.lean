/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.MasterM1
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.MasterM2
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.MasterM3
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.MasterM4
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.Shards.BernAll184
public import LeanPool.Kepler.Nli.Banks.Rest.NliBanks17
public import LeanPool.Kepler.Text.Packing.Ox3q1h.RealModel

/-!
# Close All230

Kepler.Nli.OxCompact.Masters.CloseAll230 — All 230/230 verbatim `nliOx3q1h_n{0..4}_i{0..45}` +
`nliOx3q1h : ox3q1hP25`.

Derived purely from the 4 Master Parametric Theorems (`MasterM1..M4`) + exact 2D `BernAll184` +
linear `linarith`.
ZERO edits to `Kepler/Text/`; TRUE STANDARD THREE (`[propext, Classical.choice, Quot.sound]`).
-/

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters.CloseAll230

open OxI Kepler.Geom Kepler.Text Kepler.Text.Fan
open Kepler.Nli.Engines.OxCompact Kepler.Nli.OxCompact.Masters
open Kepler.Nli.OxCompact.Masters.Shards.M2DCfg
open Kepler.Nli.OxCompact.Masters.Shards.BernAll184


private theorem ox_eq_Q (lm1 lm4 : Bool) (cB cA cBb cC : QR) (rB rA rBb rC y1 y2 y3 y4 y5 y6 : ℝ)
    (hB : (qrToQ cB : ℝ) = rB) (hA : (qrToQ cA : ℝ) = rA)
    (hBb : (qrToQ cBb : ℝ) = rBb) (hC : (qrToQ cC : ℝ) = rC)
    (hpos : 0 < oxGenFCfg ⟨false, false, vec6 lm1 true true lm4 true true, cB, cA, cBb, cC⟩ (vec6 y1
      y2 y3 y4 y5 y6)) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + rB * dihY y1 y2 y3 y4 y5 y6 + rA * y1 + rBb * (y2 + y3 + y5
      + y6) + rC > 0 := by
  have hB' : ((((cB.n : ℚ) / ((cB.d : ℚ) + 1) : ℚ) : ℝ)) = rB := hB
  have hA' : ((((cA.n : ℚ) / ((cA.d : ℚ) + 1) : ℚ) : ℝ)) = rA := hA
  have hBb' : ((((cBb.n : ℚ) / ((cBb.d : ℚ) + 1) : ℚ) : ℝ)) = rBb := hBb
  have hC' : ((((cC.n : ℚ) / ((cC.d : ℚ) + 1) : ℚ) : ℝ)) = rC := hC
  unfold oxGenFCfg oxGenF at hpos
  simp only [vec6, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, add_zero, hB', hA', hBb', hC']
    at hpos
  exact hpos

private theorem ox_eq_H (lm1 lm4 : Bool) (cB cA cBb cC : QR) (rB rA rBb rC y1 y2 y3 y4 y5 y6 : ℝ)
    (hB : (qrToQ cB : ℝ) = rB) (hA : (qrToQ cA : ℝ) = rA)
    (hBb : (qrToQ cBb : ℝ) = rBb) (hC : (qrToQ cC : ℝ) = rC)
    (hpos : 0 < oxGenFCfg ⟨true, true, vec6 lm1 true true lm4 true true, cB, cA, cBb, cC⟩ (vec6 y1
      y2 y3 y4 y5 y6)) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + rB * dihY y1 y2 y3 y4
      y5 y6 + rA * y1 + rBb * (y2 + y3 + y5 + y6) + rC > 0 := by
  have hB' : ((((cB.n : ℚ) / ((cB.d : ℚ) + 1) : ℚ) : ℝ)) = rB := hB
  have hA' : ((((cA.n : ℚ) / ((cA.d : ℚ) + 1) : ℚ) : ℝ)) = rA := hA
  have hBb' : ((((cBb.n : ℚ) / ((cBb.d : ℚ) + 1) : ℚ) : ℝ)) = rBb := hBb
  have hC' : ((((cC.n : ℚ) / ((cC.d : ℚ) + 1) : ℚ) : ℝ)) = rC := hC
  unfold oxGenFCfg oxGenF at hpos
  simp only [vec6, ↓reduceIte, one_mul, hB', hA', hBb', hC'] at hpos
  linarith

private theorem ox_wing_mem {y : ℝ} (hl : (2 : ℝ) ≤ y) (hh : y ≤ 2 * hminus) :
    (qrToQ wLoQR : ℝ) ≤ y ∧ y ≤ (qrToQ wHiQR : ℝ) := by
  have hmn := Kepler.NliBanks17.nb17_two_hminus_bounds
  dsimp [wLoQR, wHiQR]; simp only [qrToQ_eq_div]; constructor <;> linarith [hmn.2]

private theorem qr_le_R {a b : QR} (h : a.le b = true) : (qrToQ a : ℝ) ≤ (qrToQ b : ℝ) := by
  exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_le a b).mp h

private theorem ox_lin_env : h0 = (1.26 : ℝ) ∧ hplus = (1.3254 : ℝ) ∧
    (1.23175 : ℝ) ≤ hminus ∧ hminus ≤ 1.23176 ∧
    (3.14159265358979323846 : ℝ) < Real.pi ∧ Real.pi < 3.14159265358979323847 :=
  ⟨rfl, rfl, Kepler.NliBanks17.nb17_hminus_bounds.1, Kepler.NliBanks17.nb17_hminus_bounds.2,
    Real.pi_gt_d20, Real.pi_lt_d20⟩

private theorem close_Q_L {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLo_Q_L cdHi_Q_L pLo_Q_L pHi_Q_L false cB cA cBb cC a1 b1 a4 b4 =
      true)
    (h1l_ok : (root2_Q_L.lo 0).le a1 = true) (h1h_ok : b1.le (root2_Q_L.hi 0) = true)
    (h4l_ok : (root2_Q_L.lo 1).le a4 = true) (h4h_ok : b4.le (root2_Q_L.hi 1) = true)
    {rB rA rBb rC l1 u1 l4 u4 : ℝ}
    (hB : (qrToQ cB : ℝ) = rB) (hA : (qrToQ cA : ℝ) = rA) (hBb : (qrToQ cBb : ℝ) = rBb) (hC : (qrToQ
      cC : ℝ) = rC)
    (hl1 : (qrToQ a1 : ℝ) ≤ l1) (hu1 : u1 ≤ (qrToQ b1 : ℝ)) (hl4 : (qrToQ a4 : ℝ) ≤ l4) (hu4 : u4 ≤
      (qrToQ b4 : ℝ))
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1l : l1 ≤ y1) (h1h : y1 ≤ u1) (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3
      ≤ 2 * hminus)
    (h4l : l4 ≤ y4) (h4h : y4 ≤ u4) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6
      ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + rB * dihY y1 y2 y3 y4 y5 y6 + rA * y1 + rBb * (y2 + y3 + y5
      + y6) + rC > 0 :=
  ox_eq_Q true true cB cA cBb cC rB rA rBb rC y1 y2 y3 y4 y5 y6 hB hA hBb hC
    (master_Q_L hbern ⟨qr_le_R h1l_ok, qr_le_R h1h_ok⟩ ⟨qr_le_R h4l_ok, qr_le_R h4h_ok⟩
      ⟨le_trans hl1 h1l, le_trans h1h hu1⟩ (ox_wing_mem h2l h2h) (ox_wing_mem h3l h3h)
      ⟨le_trans hl4 h4l, le_trans h4h hu4⟩ (ox_wing_mem h5l h5h) (ox_wing_mem h6l h6h))

private theorem close_Q_H {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLo_Q_H cdHi_Q_H pLo_Q_H pHi_Q_H false cB cA cBb cC a1 b1 a4 b4 =
      true)
    (h1l_ok : (root2_Q_H.lo 0).le a1 = true) (h1h_ok : b1.le (root2_Q_H.hi 0) = true)
    (h4l_ok : (root2_Q_H.lo 1).le a4 = true) (h4h_ok : b4.le (root2_Q_H.hi 1) = true)
    {rB rA rBb rC l1 u1 l4 u4 : ℝ}
    (hB : (qrToQ cB : ℝ) = rB) (hA : (qrToQ cA : ℝ) = rA) (hBb : (qrToQ cBb : ℝ) = rBb) (hC : (qrToQ
      cC : ℝ) = rC)
    (hl1 : (qrToQ a1 : ℝ) ≤ l1) (hu1 : u1 ≤ (qrToQ b1 : ℝ)) (hl4 : (qrToQ a4 : ℝ) ≤ l4) (hu4 : u4 ≤
      (qrToQ b4 : ℝ))
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1l : l1 ≤ y1) (h1h : y1 ≤ u1) (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3
      ≤ 2 * hminus)
    (h4l : l4 ≤ y4) (h4h : y4 ≤ u4) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6
      ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + rB * dihY y1 y2 y3 y4 y5 y6 + rA * y1 + rBb * (y2 + y3 + y5
      + y6) + rC > 0 :=
  ox_eq_Q false true cB cA cBb cC rB rA rBb rC y1 y2 y3 y4 y5 y6 hB hA hBb hC
    (master_Q_H hbern ⟨qr_le_R h1l_ok, qr_le_R h1h_ok⟩ ⟨qr_le_R h4l_ok, qr_le_R h4h_ok⟩
      ⟨le_trans hl1 h1l, le_trans h1h hu1⟩ (ox_wing_mem h2l h2h) (ox_wing_mem h3l h3h)
      ⟨le_trans hl4 h4l, le_trans h4h hu4⟩ (ox_wing_mem h5l h5h) (ox_wing_mem h6l h6h))

private theorem close_H_LL {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLo_H_LL cdHi_H_LL pLo_H_LL pHi_H_LL true cB cA cBb cC a1 b1 a4 b4
      = true)
    (h1l_ok : (root2_H_LL.lo 0).le a1 = true) (h1h_ok : b1.le (root2_H_LL.hi 0) = true)
    (h4l_ok : (root2_H_LL.lo 1).le a4 = true) (h4h_ok : b4.le (root2_H_LL.hi 1) = true)
    {rB rA rBb rC l1 u1 l4 u4 : ℝ}
    (hB : (qrToQ cB : ℝ) = rB) (hA : (qrToQ cA : ℝ) = rA) (hBb : (qrToQ cBb : ℝ) = rBb) (hC : (qrToQ
      cC : ℝ) = rC)
    (hl1 : (qrToQ a1 : ℝ) ≤ l1) (hu1 : u1 ≤ (qrToQ b1 : ℝ)) (hl4 : (qrToQ a4 : ℝ) ≤ l4) (hu4 : u4 ≤
      (qrToQ b4 : ℝ))
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1l : l1 ≤ y1) (h1h : y1 ≤ u1) (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3
      ≤ 2 * hminus)
    (h4l : l4 ≤ y4) (h4h : y4 ≤ u4) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6
      ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + rB * dihY y1 y2 y3 y4
      y5 y6 + rA * y1 + rBb * (y2 + y3 + y5 + y6) + rC > 0 :=
  ox_eq_H true true cB cA cBb cC rB rA rBb rC y1 y2 y3 y4 y5 y6 hB hA hBb hC
    (master_H_LL hbern ⟨qr_le_R h1l_ok, qr_le_R h1h_ok⟩ ⟨qr_le_R h4l_ok, qr_le_R h4h_ok⟩
      ⟨le_trans hl1 h1l, le_trans h1h hu1⟩ (ox_wing_mem h2l h2h) (ox_wing_mem h3l h3h)
      ⟨le_trans hl4 h4l, le_trans h4h hu4⟩ (ox_wing_mem h5l h5h) (ox_wing_mem h6l h6h))

private theorem close_H_HL {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLo_H_HL cdHi_H_HL pLo_H_HL pHi_H_HL true cB cA cBb cC a1 b1 a4 b4
      = true)
    (h1l_ok : (root2_H_HL.lo 0).le a1 = true) (h1h_ok : b1.le (root2_H_HL.hi 0) = true)
    (h4l_ok : (root2_H_HL.lo 1).le a4 = true) (h4h_ok : b4.le (root2_H_HL.hi 1) = true)
    {rB rA rBb rC l1 u1 l4 u4 : ℝ}
    (hB : (qrToQ cB : ℝ) = rB) (hA : (qrToQ cA : ℝ) = rA) (hBb : (qrToQ cBb : ℝ) = rBb) (hC : (qrToQ
      cC : ℝ) = rC)
    (hl1 : (qrToQ a1 : ℝ) ≤ l1) (hu1 : u1 ≤ (qrToQ b1 : ℝ)) (hl4 : (qrToQ a4 : ℝ) ≤ l4) (hu4 : u4 ≤
      (qrToQ b4 : ℝ))
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1l : l1 ≤ y1) (h1h : y1 ≤ u1) (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3
      ≤ 2 * hminus)
    (h4l : l4 ≤ y4) (h4h : y4 ≤ u4) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6
      ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + rB * dihY y1 y2 y3 y4
      y5 y6 + rA * y1 + rBb * (y2 + y3 + y5 + y6) + rC > 0 :=
  ox_eq_H false true cB cA cBb cC rB rA rBb rC y1 y2 y3 y4 y5 y6 hB hA hBb hC
    (master_H_HL hbern ⟨qr_le_R h1l_ok, qr_le_R h1h_ok⟩ ⟨qr_le_R h4l_ok, qr_le_R h4h_ok⟩
      ⟨le_trans hl1 h1l, le_trans h1h hu1⟩ (ox_wing_mem h2l h2h) (ox_wing_mem h3l h3h)
      ⟨le_trans hl4 h4l, le_trans h4h hu4⟩ (ox_wing_mem h5l h5h) (ox_wing_mem h6l h6h))

private theorem close_H_LH_neg {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLo_H_LH_neg cdHi_H_LH_neg pLo_H_LH_neg pHi_H_LH_neg true cB cA cBb
      cC a1 b1 a4 b4 = true)
    (h1l_ok : (root2_H_LH_neg.lo 0).le a1 = true) (h1h_ok : b1.le (root2_H_LH_neg.hi 0) = true)
    (h4l_ok : (root2_H_LH_neg.lo 1).le a4 = true) (h4h_ok : b4.le (root2_H_LH_neg.hi 1) = true)
    {rB rA rBb rC l1 u1 l4 u4 : ℝ}
    (hB : (qrToQ cB : ℝ) = rB) (hA : (qrToQ cA : ℝ) = rA) (hBb : (qrToQ cBb : ℝ) = rBb) (hC : (qrToQ
      cC : ℝ) = rC)
    (hl1 : (qrToQ a1 : ℝ) ≤ l1) (hu1 : u1 ≤ (qrToQ b1 : ℝ)) (hl4 : (qrToQ a4 : ℝ) ≤ l4) (hu4 : u4 ≤
      (qrToQ b4 : ℝ))
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1l : l1 ≤ y1) (h1h : y1 ≤ u1) (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3
      ≤ 2 * hminus)
    (h4l : l4 ≤ y4) (h4h : y4 ≤ u4) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6
      ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + rB * dihY y1 y2 y3 y4
      y5 y6 + rA * y1 + rBb * (y2 + y3 + y5 + y6) + rC > 0 :=
  ox_eq_H true false cB cA cBb cC rB rA rBb rC y1 y2 y3 y4 y5 y6 hB hA hBb hC
    (master_H_LH_neg hbern ⟨qr_le_R h1l_ok, qr_le_R h1h_ok⟩ ⟨qr_le_R h4l_ok, qr_le_R h4h_ok⟩
      ⟨le_trans hl1 h1l, le_trans h1h hu1⟩ (ox_wing_mem h2l h2h) (ox_wing_mem h3l h3h)
      ⟨le_trans hl4 h4l, le_trans h4h hu4⟩ (ox_wing_mem h5l h5h) (ox_wing_mem h6l h6h))

private theorem close_H_HH_neg {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLo_H_HH_neg cdHi_H_HH_neg pLo_H_HH_neg pHi_H_HH_neg true cB cA cBb
      cC a1 b1 a4 b4 = true)
    (h1l_ok : (root2_H_HH_neg.lo 0).le a1 = true) (h1h_ok : b1.le (root2_H_HH_neg.hi 0) = true)
    (h4l_ok : (root2_H_HH_neg.lo 1).le a4 = true) (h4h_ok : b4.le (root2_H_HH_neg.hi 1) = true)
    {rB rA rBb rC l1 u1 l4 u4 : ℝ}
    (hB : (qrToQ cB : ℝ) = rB) (hA : (qrToQ cA : ℝ) = rA) (hBb : (qrToQ cBb : ℝ) = rBb) (hC : (qrToQ
      cC : ℝ) = rC)
    (hl1 : (qrToQ a1 : ℝ) ≤ l1) (hu1 : u1 ≤ (qrToQ b1 : ℝ)) (hl4 : (qrToQ a4 : ℝ) ≤ l4) (hu4 : u4 ≤
      (qrToQ b4 : ℝ))
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1l : l1 ≤ y1) (h1h : y1 ≤ u1) (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3
      ≤ 2 * hminus)
    (h4l : l4 ≤ y4) (h4h : y4 ≤ u4) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6
      ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + rB * dihY y1 y2 y3 y4
      y5 y6 + rA * y1 + rBb * (y2 + y3 + y5 + y6) + rC > 0 :=
  ox_eq_H false false cB cA cBb cC rB rA rBb rC y1 y2 y3 y4 y5 y6 hB hA hBb hC
    (master_H_HH_neg hbern ⟨qr_le_R h1l_ok, qr_le_R h1h_ok⟩ ⟨qr_le_R h4l_ok, qr_le_R h4h_ok⟩
      ⟨le_trans hl1 h1l, le_trans h1h hu1⟩ (ox_wing_mem h2l h2h) (ox_wing_mem h3l h3h)
      ⟨le_trans hl4 h4l, le_trans h4h hu4⟩ (ox_wing_mem h5l h5h) (ox_wing_mem h6l h6h))

private theorem close_H_pos_252_L {cB cA cBb cC a1 b1 : QR}
    (hbern : checkSlice7Corners cdLo_H_pos_252_L cdHi_H_pos_252_L pLo_H_pos_252_L pHi_H_pos_252_L
      true cB cA cBb cC a1 b1 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ = true)
    (h1l_ok : (root2_H_pos_252_L.lo 0).le a1 = true) (h1h_ok : b1.le (root2_H_pos_252_L.hi 0) =
      true)
    {rB rA rBb rC l1 u1 l4 u4 : ℝ}
    (hB : (qrToQ cB : ℝ) = rB) (hA : (qrToQ cA : ℝ) = rA) (hBb : (qrToQ cBb : ℝ) = rBb) (hC : (qrToQ
      cC : ℝ) = rC)
    (hl1 : (qrToQ a1 : ℝ) ≤ l1) (hu1 : u1 ≤ (qrToQ b1 : ℝ))
    (hl4 : (qrToQ (⟨(63 : Int), 24⟩ : QR) : ℝ) ≤ l4) (hu4 : u4 ≤ (qrToQ (⟨(6627 : Int), 2499⟩ : QR)
      : ℝ))
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1l : l1 ≤ y1) (h1h : y1 ≤ u1) (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3
      ≤ 2 * hminus)
    (h4l : l4 ≤ y4) (h4h : y4 ≤ u4) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6
      ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + rB * dihY y1 y2 y3 y4
      y5 y6 + rA * y1 + rBb * (y2 + y3 + y5 + y6) + rC > 0 :=
  ox_eq_H true false cB cA cBb cC rB rA rBb rC y1 y2 y3 y4 y5 y6 hB hA hBb hC
    (master_H_pos_252_L hbern ⟨qr_le_R h1l_ok, qr_le_R h1h_ok⟩
      ⟨le_trans hl1 h1l, le_trans h1h hu1⟩ (ox_wing_mem h2l h2h) (ox_wing_mem h3l h3h)
      ⟨le_trans hl4 h4l, le_trans h4h hu4⟩ (ox_wing_mem h5l h5h) (ox_wing_mem h6l h6h))

private theorem close_H_pos_252_H {cB cA cBb cC a1 b1 : QR}
    (hbern : checkSlice7Corners cdLo_H_pos_252_H cdHi_H_pos_252_H pLo_H_pos_252_H pHi_H_pos_252_H
      true cB cA cBb cC a1 b1 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ = true)
    (hBb_ok : Shards.WingCfg.cfg_H_pos_252_H_d1.cBb.le cBb = true)
    (h1l_ok : (root2_H_pos_252_H.lo 0).le a1 = true) (h1h_ok : b1.le (root2_H_pos_252_H.hi 0) =
      true)
    {rB rA rBb rC l1 u1 l4 u4 : ℝ}
    (hB : (qrToQ cB : ℝ) = rB) (hA : (qrToQ cA : ℝ) = rA) (hBb : (qrToQ cBb : ℝ) = rBb) (hC : (qrToQ
      cC : ℝ) = rC)
    (hl1 : (qrToQ a1 : ℝ) ≤ l1) (hu1 : u1 ≤ (qrToQ b1 : ℝ))
    (hl4 : (qrToQ (⟨(63 : Int), 24⟩ : QR) : ℝ) ≤ l4) (hu4 : u4 ≤ (qrToQ (⟨(6627 : Int), 2499⟩ : QR)
      : ℝ))
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1l : l1 ≤ y1) (h1h : y1 ≤ u1) (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3
      ≤ 2 * hminus)
    (h4l : l4 ≤ y4) (h4h : y4 ≤ u4) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6
      ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + rB * dihY y1 y2 y3 y4
      y5 y6 + rA * y1 + rBb * (y2 + y3 + y5 + y6) + rC > 0 :=
  ox_eq_H false false cB cA cBb cC rB rA rBb rC y1 y2 y3 y4 y5 y6 hB hA hBb hC
    (master_H_pos_252_H hbern (qr_le_R hBb_ok) ⟨qr_le_R h1l_ok, qr_le_R h1h_ok⟩
      ⟨le_trans hl1 h1l, le_trans h1h hu1⟩ (ox_wing_mem h2l h2h) (ox_wing_mem h3l h3h)
      ⟨le_trans hl4 h4l, le_trans h4h hu4⟩ (ox_wing_mem h5l h5h) (ox_wing_mem h6l h6h))

private theorem ox_pt_2_lo {a : QR} (h : a.le ⟨2, 0⟩ = true) : (qrToQ a : ℝ) ≤ 2 :=
  le_trans (qr_le_R h) (by rw [qrToQ_eq_div]; norm_num)
private theorem ox_pt_2_hi {b : QR} (h : (⟨2, 0⟩ : QR).le b = true) : (2 : ℝ) ≤ (qrToQ b : ℝ) :=
  le_trans (by rw [qrToQ_eq_div]; norm_num) (qr_le_R h)
private theorem ox_pt_2h0 : 2 * h0 = (qrToQ ⟨63, 24⟩ : ℝ) := by
  rw [ox_lin_env.1, qrToQ_eq_div]
  norm_num
private theorem ox_pt_2hp : 2 * hplus = (qrToQ ⟨6627, 2499⟩ : ℝ) := by
  rw [ox_lin_env.2.1, qrToQ_eq_div]
  norm_num
private theorem ox_pt_hhp : h0 + hplus = (qrToQ ⟨12927, 4999⟩ : ℝ) := by
  rw [ox_lin_env.1, ox_lin_env.2.1, qrToQ_eq_div]
  norm_num
private theorem ox_pt_1h0_3hp : 1 * h0 / 2 + 3 * hplus / 2 = (qrToQ ⟨26181, 9999⟩ : ℝ) := by
  rw [ox_lin_env.1, ox_lin_env.2.1, qrToQ_eq_div]; norm_num
private theorem ox_pt_3h0_5hp : 3 * h0 / 4 + 5 * hplus / 4 = (qrToQ ⟨10407, 3999⟩ : ℝ) := by
  rw [ox_lin_env.1, ox_lin_env.2.1, qrToQ_eq_div]; norm_num
private theorem ox_pt_3h0_1hp : 3 * h0 / 2 + 1 * hplus / 2 = (qrToQ ⟨25527, 9999⟩ : ℝ) := by
  rw [ox_lin_env.1, ox_lin_env.2.1, qrToQ_eq_div]; norm_num
private theorem ox_pt_7h0_1hp : 7 * h0 / 4 + 1 * hplus / 4 = (qrToQ ⟨50727, 19999⟩ : ℝ) := by
  rw [ox_lin_env.1, ox_lin_env.2.1, qrToQ_eq_div]; norm_num

private theorem ox_pt_2h0_lo {a : QR} (h : a.le ⟨63, 24⟩ = true) : (qrToQ a : ℝ) ≤ 2 * h0 :=
  ox_pt_2h0.symm ▸ qr_le_R h
private theorem ox_pt_2h0_hi {b : QR} (h : (⟨63, 24⟩ : QR).le b = true) : 2 * h0 ≤ (qrToQ b : ℝ) :=
  ox_pt_2h0.symm ▸ qr_le_R h
private theorem ox_pt_2hp_lo {a : QR} (h : a.le ⟨6627, 2499⟩ = true) : (qrToQ a : ℝ) ≤ 2 * hplus :=
  ox_pt_2hp.symm ▸ qr_le_R h
private theorem ox_pt_2hp_hi {b : QR} (h : (⟨6627, 2499⟩ : QR).le b = true) : 2 * hplus ≤ (qrToQ b :
  ℝ) :=
  ox_pt_2hp.symm ▸ qr_le_R h
private theorem ox_pt_hhp_lo {a : QR} (h : a.le ⟨12927, 4999⟩ = true) : (qrToQ a : ℝ) ≤ h0 + hplus
  :=
  ox_pt_hhp.symm ▸ qr_le_R h
private theorem ox_pt_hhp_hi {b : QR} (h : (⟨12927, 4999⟩ : QR).le b = true) : h0 + hplus ≤ (qrToQ b
  : ℝ) :=
  ox_pt_hhp.symm ▸ qr_le_R h
private theorem ox_pt_1h0_3hp_lo {a : QR} (h : a.le ⟨26181, 9999⟩ = true) : (qrToQ a : ℝ) ≤ 1 * h0 /
  2 + 3 * hplus / 2 :=
  ox_pt_1h0_3hp.symm ▸ qr_le_R h
private theorem ox_pt_1h0_3hp_hi {b : QR} (h : (⟨26181, 9999⟩ : QR).le b = true) : 1 * h0 / 2 + 3 *
  hplus / 2 ≤ (qrToQ b : ℝ) :=
  ox_pt_1h0_3hp.symm ▸ qr_le_R h
private theorem ox_pt_3h0_5hp_lo {a : QR} (h : a.le ⟨10407, 3999⟩ = true) : (qrToQ a : ℝ) ≤ 3 * h0 /
  4 + 5 * hplus / 4 :=
  ox_pt_3h0_5hp.symm ▸ qr_le_R h
private theorem ox_pt_3h0_5hp_hi {b : QR} (h : (⟨10407, 3999⟩ : QR).le b = true) : 3 * h0 / 4 + 5 *
  hplus / 4 ≤ (qrToQ b : ℝ) :=
  ox_pt_3h0_5hp.symm ▸ qr_le_R h
private theorem ox_pt_3h0_1hp_lo {a : QR} (h : a.le ⟨25527, 9999⟩ = true) : (qrToQ a : ℝ) ≤ 3 * h0 /
  2 + 1 * hplus / 2 :=
  ox_pt_3h0_1hp.symm ▸ qr_le_R h
private theorem ox_pt_3h0_1hp_hi {b : QR} (h : (⟨25527, 9999⟩ : QR).le b = true) : 3 * h0 / 2 + 1 *
  hplus / 2 ≤ (qrToQ b : ℝ) :=
  ox_pt_3h0_1hp.symm ▸ qr_le_R h
private theorem ox_pt_7h0_1hp_lo {a : QR} (h : a.le ⟨50727, 19999⟩ = true) : (qrToQ a : ℝ) ≤ 7 * h0
  / 4 + 1 * hplus / 4 :=
  ox_pt_7h0_1hp.symm ▸ qr_le_R h
private theorem ox_pt_7h0_1hp_hi {b : QR} (h : (⟨50727, 19999⟩ : QR).le b = true) : 7 * h0 / 4 + 1 *
  hplus / 4 ≤ (qrToQ b : ℝ) :=
  ox_pt_7h0_1hp.symm ▸ qr_le_R h

private theorem ox_2hm_lo : (2 * 1.23175 : ℝ) ≤ 2 * hminus := by linarith only [ox_lin_env.2.2.1]
private theorem ox_2hm_hi : 2 * hminus ≤ (2 * 1.23176 : ℝ) := by linarith only [ox_lin_env.2.2.2.1]

private theorem ofSci_eq_div_R (m e : Nat) :
    (OfScientific.ofScientific m true e : ℝ) = (m : ℝ) / (10 : ℝ) ^ e := by
  rw [← Rat.cast_ofScientific]
  have hq : (OfScientific.ofScientific m true e : ℚ) = (m : ℚ) / (10 : ℚ) ^ e := by
    change Rat.ofScientific m true e = _
    rw [Rat.ofScientific_true_def, Rat.mkRat_eq_div]; push_cast; rfl
  rw [hq]; push_cast; rfl

private theorem qrToQ_pos_sci {n : Int} {d m e : Nat}
    (h : n * (10 ^ e : Int) = (m : Int) * ((d : Int) + 1)) :
    (qrToQ ⟨n, d⟩ : ℝ) = OfScientific.ofScientific m true e := by
  have hd : ((d : ℝ) + 1) ≠ 0 := by positivity
  have h10 : ((10 : ℝ) ^ e) ≠ 0 := by positivity
  rw [qrToQ_eq_div, ofSci_eq_div_R, div_eq_div_iff hd h10]
  exact_mod_cast h

private theorem qrToQ_neg_sci {n : Int} {d m e : Nat}
    (h : n * (10 ^ e : Int) = -((m : Int) * ((d : Int) + 1))) :
    (qrToQ ⟨n, d⟩ : ℝ) = -(OfScientific.ofScientific m true e) := by
  have hd : ((d : ℝ) + 1) ≠ 0 := by positivity
  have h10 : ((10 : ℝ) ^ e) ≠ 0 := by positivity
  rw [qrToQ_eq_div, ofSci_eq_div_R, ← neg_div, div_eq_div_iff hd h10]
  have h' : (n : ℝ) * ((10 : ℝ) ^ e) = -((m : ℝ) * ((d : ℝ) + 1)) := by exact_mod_cast h
  linarith only [h']

private theorem ox_pt_2hm_lo {a : QR} (h : a.le ⟨4927, 1999⟩ = true) : (qrToQ a : ℝ) ≤ 2 * hminus :=
  le_trans (qr_le_R h) (by have := ox_lin_env.2.2.1; rw [qrToQ_eq_div]; linarith)
private theorem ox_pt_2hm_hi {b : QR} (h : (⟨15397, 6249⟩ : QR).le b = true) : 2 * hminus ≤ (qrToQ b
  : ℝ) :=
  le_trans (by have := ox_lin_env.2.2.2.1; rw [qrToQ_eq_div]; linarith) (qr_le_R h)
private theorem ox_pt_hm1_lo {a : QR} (h : a.le ⟨8927, 3999⟩ = true) : (qrToQ a : ℝ) ≤ hminus + 1 :=
  le_trans (qr_le_R h) (by have := ox_lin_env.2.2.1; rw [qrToQ_eq_div]; linarith)
private theorem ox_pt_hm1_hi {b : QR} (h : (⟨27897, 12499⟩ : QR).le b = true) : hminus + 1 ≤ (qrToQ
  b : ℝ) :=
  le_trans (by have := ox_lin_env.2.2.2.1; rw [qrToQ_eq_div]; linarith) (qr_le_R h)
private theorem ox_pt_hm2_lo {a : QR} (h : a.le ⟨16927, 7999⟩ = true) : (qrToQ a : ℝ) ≤ 1 * hminus /
  2 + 3 / 2 :=
  le_trans (qr_le_R h) (by have := ox_lin_env.2.2.1; rw [qrToQ_eq_div]; linarith)
private theorem ox_pt_hm2_hi {b : QR} (h : (⟨52897, 24999⟩ : QR).le b = true) : 1 * hminus / 2 + 3 /
  2 ≤ (qrToQ b : ℝ) :=
  le_trans (by have := ox_lin_env.2.2.2.1; rw [qrToQ_eq_div]; linarith) (qr_le_R h)
private theorem ox_pt_hm4_lo {a : QR} (h : a.le ⟨32927, 15999⟩ = true) : (qrToQ a : ℝ) ≤ 1 * hminus
  / 4 + 7 / 4 :=
  le_trans (qr_le_R h) (by have := ox_lin_env.2.2.1; rw [qrToQ_eq_div]; linarith)
private theorem ox_pt_hm4_hi {b : QR} (h : (⟨102897, 49999⟩ : QR).le b = true) : 1 * hminus / 4 + 7
  / 4 ≤ (qrToQ b : ℝ) :=
  le_trans (by have := ox_lin_env.2.2.2.1; rw [qrToQ_eq_div]; linarith) (qr_le_R h)

private theorem mul_le_max_ep {a b x c : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    c * x ≤ max (c * a) (c * b) := by
  rcases le_total 0 c with hc | hc
  · exact le_trans (mul_le_mul_of_nonneg_left hb hc) (le_max_right _ _)
  · exact le_trans (mul_le_mul_of_nonpos_left ha hc) (le_max_left _ _)

private theorem ox_n0_close {l1 u1 y1 y12 y23 y34 y41 cPi cA c12 c23 c34 c41 cC : ℝ}
    (h1l : l1 ≤ y1) (h1h : y1 ≤ u1)
    (h12l : 2 ≤ y12) (h12h : y12 ≤ 2 * hminus)
    (h23l : 2 ≤ y23) (h23h : y23 ≤ 2 * hminus)
    (h34l : 2 ≤ y34) (h34h : y34 ≤ 2 * hminus)
    (h41l : 2 ≤ y41) (h41h : y41 ≤ 2 * hminus)
    (hsum : max ((2 * cPi) * (3.14159265358979323846 : ℝ)) ((2 * cPi) * (3.14159265358979323847 :
      ℝ)) +
      max (cA * l1) (cA * u1) +
      max (c12 * 2) (c12 * (2 * 1.23176)) +
      max (c23 * 2) (c23 * (2 * 1.23176)) +
      max (c34 * 2) (c34 * (2 * 1.23176)) +
      max (c41 * 2) (c41 * (2 * 1.23176)) + cC < 0) :
    2 * Real.pi * cPi + cA * y1 + c12 * y12 + c23 * y23 + c34 * y34 + c41 * y41 + cC < 0 := by
  have h2hm : 2 * hminus ≤ (2 * 1.23176 : ℝ) := by linarith [ox_lin_env.2.2.2.1]
  have hpi := mul_le_max_ep (c := 2 * cPi) (le_of_lt ox_lin_env.2.2.2.2.1) (le_of_lt
    ox_lin_env.2.2.2.2.2)
  have hpi_eq : 2 * Real.pi * cPi = (2 * cPi) * Real.pi := by ring
  have hy1 := mul_le_max_ep (c := cA) h1l h1h
  have hy12 := mul_le_max_ep (c := c12) h12l (le_trans h12h h2hm)
  have hy23 := mul_le_max_ep (c := c23) h23l (le_trans h23h h2hm)
  have hy34 := mul_le_max_ep (c := c34) h34l (le_trans h34h h2hm)
  have hy41 := mul_le_max_ep (c := c41) h41l (le_trans h41h h2hm)
  rw [hpi_eq]
  linarith only [hpi, hy1, hy12, hy23, hy34, hy41, hsum]

/-- Prove the sign of an exact rational coefficient by kernel computation. -/
macro (name := oxRationalSign) "ox_qr" : tactic =>
  `(tactic| (
    first
    | (with_reducible apply qrToQ_pos_sci; decide)
    | (with_reducible apply qrToQ_neg_sci; decide)))
/-- Check a rational lower endpoint for the Ox3q1h edge bounds. -/
macro (name := oxLowerEndpoint) "ox_bnd_lo" : tactic =>
  `(tactic| (
    first
    | (with_reducible apply ox_pt_2_lo; decide)
    | (with_reducible apply ox_pt_2hm_lo; decide)
    | (with_reducible apply ox_pt_2h0_lo; decide)
    | (with_reducible apply ox_pt_hhp_lo; decide)
    | (with_reducible apply ox_pt_hm1_lo; decide)
    | (with_reducible apply ox_pt_hm2_lo; decide)
    | (with_reducible apply ox_pt_1h0_3hp_lo; decide)
    | (with_reducible apply ox_pt_3h0_1hp_lo; decide)
    | (with_reducible apply ox_pt_3h0_5hp_lo; decide)
    | (with_reducible apply ox_pt_7h0_1hp_lo; decide)
    | (with_reducible apply ox_pt_hm4_lo; decide)
    | (with_reducible apply ox_pt_2hp_lo; decide)))
/-- Check a rational upper endpoint for the Ox3q1h edge bounds. -/
macro (name := oxUpperEndpoint) "ox_bnd_hi" : tactic =>
  `(tactic| (
    first
    | (with_reducible apply ox_pt_2hm_hi; decide)
    | (with_reducible apply ox_pt_2hp_hi; decide)
    | (with_reducible apply ox_pt_2h0_hi; decide)
    | (with_reducible apply ox_pt_hm1_hi; decide)
    | (with_reducible apply ox_pt_hhp_hi; decide)
    | (with_reducible apply ox_pt_hm2_hi; decide)
    | (with_reducible apply ox_pt_1h0_3hp_hi; decide)
    | (with_reducible apply ox_pt_3h0_1hp_hi; decide)
    | (with_reducible apply ox_pt_3h0_5hp_hi; decide)
    | (with_reducible apply ox_pt_7h0_1hp_hi; decide)
    | (with_reducible apply ox_pt_hm4_hi; decide)
    | (with_reducible apply ox_pt_2_hi; decide)))
/-- Introduce the edge bounds and apply the zero-cell closure theorem. -/
macro (name := oxTrivialCell) "ox_n0" : tactic =>
  `(tactic| (
    intro y1 y12 y23 y34 y41 h1l h1h h12l h12h h23l h23h h34l h34h h41l h41h
    try simp only [ox_lin_env.1, ox_lin_env.2.1] at h1l h1h
    first
    | exact ox_n0_close (le_trans ox_2hm_lo h1l) h1h h12l h12h h23l h23h h34l h34h h41l h41h (by
      norm_num [max_def])
    | exact ox_n0_close h1l (le_trans h1h ox_2hm_hi) h12l h12h h23l h23h h34l h34h h41l h41h (by
      norm_num [max_def])
    | exact ox_n0_close h1l h1h h12l h12h h23l h23h h34l h34h h41l h41h (by norm_num [max_def])))
/-- Instantiate the supplied cell closure theorem with its certificate and box data. -/
macro (name := oxCloseCell) "ox_c " fn:ident b:ident : tactic =>
  `(tactic| (intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
             exact $fn $b (by decide) (by decide) (by decide) (by decide)
               (by ox_qr) (by ox_qr) (by ox_qr) (by ox_qr)
               (by ox_bnd_lo) (by ox_bnd_hi) (by ox_bnd_lo) (by ox_bnd_hi)
               h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h))
/-- Close the lower-edge wing cell using its 2.52 interval certificate. -/
macro (name := oxCloseLow252) "ox_c252L " b:ident : tactic =>
  `(tactic| (intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
             exact close_H_pos_252_L $b (by decide) (by decide)
               (by ox_qr) (by ox_qr) (by ox_qr) (by ox_qr)
               (by ox_bnd_lo) (by ox_bnd_hi) (by ox_bnd_lo) (by ox_bnd_hi)
               h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h))
/-- Close the upper-edge wing cell using its 2.52 interval certificate. -/
macro (name := oxCloseHigh252) "ox_c252H " b:ident : tactic =>
  `(tactic| (intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
             exact close_H_pos_252_H $b (by decide) (by decide) (by decide)
               (by ox_qr) (by ox_qr) (by ox_qr) (by ox_qr)
               (by ox_bnd_lo) (by ox_bnd_hi) (by ox_bnd_lo) (by ox_bnd_hi)
               h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h))

theorem nliOx3q1h_n0_i0 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.129913 + ((-0.060416) + 0.01764 + 0.045166 + 0.021777) * y1 +
  2 * (0.002372 + (-0.002372)) * y12 + 2 * ((-0.002372) + 0.002372) * y23 + 2 * (0.002372 +
  (-0.002372)) * y34 + 2 * ((-0.002372) + 0.002372) * y41 + ((-0.113134) + (-0.198777) + (-0.306092)
  + (-0.259166)) < 0) := by ox_n0
theorem nliOx3q1h_n1_i0 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + (-0.060416) * y1 + 0.002372 * (y2
  + y3 + y5 + y6) + (-0.113134) > 0) := by ox_c252L bern_nliOx3q1h_n1_i0
theorem nliOx3q1h_n2_i0 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY
  y1 y2 y3 y4 y5 y6 + 0.01764 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + (-0.198777) > 0) := by ox_c
  close_Q_L bern_nliOx3q1h_n2_i0
theorem nliOx3q1h_n3_i0 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY
  y1 y2 y3 y4 y5 y6 + 0.045166 * y1 + 0.002372 * (y2 + y3 + y5 + y6) + (-0.306092) > 0) := by ox_c
  close_Q_L bern_nliOx3q1h_n3_i0
theorem nliOx3q1h_n4_i0 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤
  y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.129913 * dihY y1 y2 y3 y4 y5 y6 + 0.021777 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) +
  (-0.259166) > 0) := by ox_c close_Q_L bern_nliOx3q1h_n4_i0
theorem nliOx3q1h_n0_i1 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.129699 + ((-0.060316) + 0.019214 + 0.021887 + 0.019214) * y1
  + 2 * (0.002264 + (-0.002264)) * y12 + 2 * ((-0.002264) + 0.002264) * y23 + 2 * (0.002264 +
  (-0.002264)) * y34 + 2 * ((-0.002264) + 0.002264) * y41 + ((-0.112116) + (-0.203309) + (-0.29619)
  + (-0.203309)) < 0) := by ox_n0
theorem nliOx3q1h_n1_i1 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.129699 * dihY y1 y2 y3 y4 y5 y6 + (-0.060316) * y1 + 0.002264 * (y2
  + y3 + y5 + y6) + (-0.112116) > 0) := by ox_c252L bern_nliOx3q1h_n1_i1
theorem nliOx3q1h_n2_i1 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129699 * dihY
  y1 y2 y3 y4 y5 y6 + 0.019214 * y1 + (-0.002264) * (y2 + y3 + y5 + y6) + (-0.203309) > 0) := by
  ox_c close_Q_L bern_nliOx3q1h_n2_i1
theorem nliOx3q1h_n3_i1 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤
  y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.129699 * dihY y1 y2 y3 y4 y5 y6 + 0.021887 * y1 + 0.002264 * (y2 + y3 + y5 + y6) + (-0.29619) >
  0) := by ox_c close_Q_L bern_nliOx3q1h_n3_i1
theorem nliOx3q1h_n4_i1 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129699 * dihY
  y1 y2 y3 y4 y5 y6 + 0.019214 * y1 + (-0.002264) * (y2 + y3 + y5 + y6) + (-0.203309) > 0) := by
  ox_c close_Q_L bern_nliOx3q1h_n4_i1
theorem nliOx3q1h_n0_i2 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.129913 + ((-0.060416) + 0.021777 + 0.045166 + 0.01764) * y1 +
  2 * (0.002372 + (-0.002372)) * y12 + 2 * ((-0.002372) + 0.002372) * y23 + 2 * (0.002372 +
  (-0.002372)) * y34 + 2 * ((-0.002372) + 0.002372) * y41 + ((-0.113134) + (-0.259166) + (-0.306092)
  + (-0.198777)) < 0) := by ox_n0
theorem nliOx3q1h_n1_i2 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + (-0.060416) * y1 + 0.002372 * (y2
  + y3 + y5 + y6) + (-0.113134) > 0) := by ox_c252L bern_nliOx3q1h_n1_i2
theorem nliOx3q1h_n2_i2 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤
  y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.129913 * dihY y1 y2 y3 y4 y5 y6 + 0.021777 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) +
  (-0.259166) > 0) := by ox_c close_Q_L bern_nliOx3q1h_n2_i2
theorem nliOx3q1h_n3_i2 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY
  y1 y2 y3 y4 y5 y6 + 0.045166 * y1 + 0.002372 * (y2 + y3 + y5 + y6) + (-0.306092) > 0) := by ox_c
  close_Q_L bern_nliOx3q1h_n3_i2
theorem nliOx3q1h_n4_i2 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY
  y1 y2 y3 y4 y5 y6 + 0.01764 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + (-0.198777) > 0) := by ox_c
  close_Q_L bern_nliOx3q1h_n4_i2
theorem nliOx3q1h_n0_i3 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.114872) + (0.133539 + 0.148605 + 0.08743 + 0.148605) * y1 +
  2 * ((-0.080919) + 0.080919) * y12 + 2 * (0.080919 + (-0.080919)) * y23 + 2 * ((-0.080919) +
  0.080919) * y34 + 2 * (0.080919 + (-0.080919)) * y41 + (0.532524 + (-0.855148) + 0.593722 +
  (-0.855148)) < 0) := by ox_n0
theorem nliOx3q1h_n1_i3 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + (-0.114872) * dihY y1 y2 y3 y4 y5 y6 + 0.133539 * y1 + (-0.080919) *
  (y2 + y3 + y5 + y6) + 0.532524 > 0) := by ox_c close_H_LH_neg bern_nliOx3q1h_n1_i3
theorem nliOx3q1h_n2_i3 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) *
  dihY y1 y2 y3 y4 y5 y6 + 0.148605 * y1 + 0.080919 * (y2 + y3 + y5 + y6) + (-0.855148) > 0) := by
  ox_c close_Q_L bern_nliOx3q1h_n2_i3
theorem nliOx3q1h_n3_i3 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) *
  dihY y1 y2 y3 y4 y5 y6 + 0.08743 * y1 + (-0.080919) * (y2 + y3 + y5 + y6) + 0.593722 > 0) := by
  ox_c close_Q_L bern_nliOx3q1h_n3_i3
theorem nliOx3q1h_n4_i3 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) *
  dihY y1 y2 y3 y4 y5 y6 + 0.148605 * y1 + 0.080919 * (y2 + y3 + y5 + y6) + (-0.855148) > 0) := by
  ox_c close_Q_L bern_nliOx3q1h_n4_i3
theorem nliOx3q1h_n0_i4 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.065103 + ((-0.008732) + 0.072591 + 0.042651 + 0.055356) * y1
  + 2 * ((-0.024884) + 0.024884) * y12 + 2 * (0.024884 + (-0.024884)) * y23 + 2 * ((-0.024884) +
  0.024884) * y34 + 2 * (0.024884 + (-0.024884)) * y41 + (0.097156 + (-0.464803) + 0.008797 +
  (-0.458108)) < 0) := by ox_n0
theorem nliOx3q1h_n1_i4 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.008732) * y1 + (-0.024884) *
  (y2 + y3 + y5 + y6) + 0.097156 > 0) := by ox_c close_H_LL bern_nliOx3q1h_n1_i4
theorem nliOx3q1h_n2_i4 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + 0.072591 * y1 + 0.024884 * (y2 + y3 + y5 + y6) + (-0.464803) > 0) := by ox_c
  close_Q_L bern_nliOx3q1h_n2_i4
theorem nliOx3q1h_n3_i4 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + 0.042651 * y1 + (-0.024884) * (y2 + y3 + y5 + y6) + 0.008797 > 0) := by ox_c
  close_Q_L bern_nliOx3q1h_n3_i4
theorem nliOx3q1h_n4_i4 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤
  y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.065103 * dihY y1 y2 y3 y4 y5 y6 + 0.055356 * y1 + 0.024884 * (y2 + y3 + y5 + y6) + (-0.458108) >
  0) := by ox_c close_Q_L bern_nliOx3q1h_n4_i4
theorem nliOx3q1h_n0_i5 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.065103 + ((-0.029778) + 0.072591 + 0.055356 + 0.072591) * y1
  + 2 * ((-0.027449) + 0.027449) * y12 + 2 * (0.027449 + (-0.027449)) * y23 + 2 * ((-0.027449) +
  0.027449) * y34 + 2 * (0.027449 + (-0.027449)) * y41 + (0.170713 + (-0.485323) + (-0.039438) +
  (-0.485323)) < 0) := by ox_n0
theorem nliOx3q1h_n1_i5 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.029778) * y1 + (-0.027449) *
  (y2 + y3 + y5 + y6) + 0.170713 > 0) := by ox_c close_H_LL bern_nliOx3q1h_n1_i5
theorem nliOx3q1h_n2_i5 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + 0.072591 * y1 + 0.027449 * (y2 + y3 + y5 + y6) + (-0.485323) > 0) := by ox_c
  close_Q_L bern_nliOx3q1h_n2_i5
theorem nliOx3q1h_n3_i5 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤
  y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.065103 * dihY y1 y2 y3 y4 y5 y6 + 0.055356 * y1 + (-0.027449) * (y2 + y3 + y5 + y6) +
  (-0.039438) > 0) := by ox_c close_Q_L bern_nliOx3q1h_n3_i5
theorem nliOx3q1h_n4_i5 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + 0.072591 * y1 + 0.027449 * (y2 + y3 + y5 + y6) + (-0.485323) > 0) := by ox_c
  close_Q_L bern_nliOx3q1h_n4_i5
theorem nliOx3q1h_n0_i6 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.065103 + ((-0.008732) + 0.055356 + 0.072591 + 0.037947) * y1
  + 2 * (0.025458 + (-0.025458)) * y12 + 2 * ((-0.025458) + 0.025458) * y23 + 2 * (0.025458 +
  (-0.025458)) * y34 + 2 * ((-0.025458) + 0.025458) * y41 + ((-0.30558) + (-0.055371) + (-0.469389)
  + 0.025236) < 0) := by ox_n0
theorem nliOx3q1h_n1_i6 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.008732) * y1 + 0.025458 * (y2
  + y3 + y5 + y6) + (-0.30558) > 0) := by ox_c close_H_LL bern_nliOx3q1h_n1_i6
theorem nliOx3q1h_n2_i6 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤
  y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.065103 * dihY y1 y2 y3 y4 y5 y6 + 0.055356 * y1 + (-0.025458) * (y2 + y3 + y5 + y6) +
  (-0.055371) > 0) := by ox_c close_Q_L bern_nliOx3q1h_n2_i6
theorem nliOx3q1h_n3_i6 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + 0.072591 * y1 + 0.025458 * (y2 + y3 + y5 + y6) + (-0.469389) > 0) := by ox_c
  close_Q_L bern_nliOx3q1h_n3_i6
theorem nliOx3q1h_n4_i6 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + 0.037947 * y1 + (-0.025458) * (y2 + y3 + y5 + y6) + 0.025236 > 0) := by ox_c
  close_Q_L bern_nliOx3q1h_n4_i6
theorem nliOx3q1h_n0_i7 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.114872) + (0.116669 + 0.08743 + 0.148605 + 0.08743) * y1 +
  2 * (0.080919 + (-0.080919)) * y12 + 2 * ((-0.080919) + 0.080919) * y23 + 2 * (0.080919 +
  (-0.080919)) * y34 + 2 * ((-0.080919) + 0.080919) * y41 + ((-0.7251449999999999) + 0.595546 +
  (-0.853324) + 0.595546) < 0) := by ox_n0
theorem nliOx3q1h_n1_i7 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + (-0.114872) * dihY y1 y2 y3 y4 y5 y6 + 0.116669 * y1 + 0.080919 * (y2
  + y3 + y5 + y6) + (-0.7251449999999999) > 0) := by ox_c close_H_LL bern_nliOx3q1h_n1_i7
theorem nliOx3q1h_n2_i7 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) *
  dihY y1 y2 y3 y4 y5 y6 + 0.08743 * y1 + (-0.080919) * (y2 + y3 + y5 + y6) + 0.595546 > 0) := by
  ox_c close_Q_L bern_nliOx3q1h_n2_i7
theorem nliOx3q1h_n3_i7 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) *
  dihY y1 y2 y3 y4 y5 y6 + 0.148605 * y1 + 0.080919 * (y2 + y3 + y5 + y6) + (-0.853324) > 0) := by
  ox_c close_Q_L bern_nliOx3q1h_n3_i7
theorem nliOx3q1h_n4_i7 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) *
  dihY y1 y2 y3 y4 y5 y6 + 0.08743 * y1 + (-0.080919) * (y2 + y3 + y5 + y6) + 0.595546 > 0) := by
  ox_c close_Q_L bern_nliOx3q1h_n4_i7
theorem nliOx3q1h_n0_i8 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.129913 + ((-0.09152) + 0.347659 + (-0.105208) + (-0.150931))
  * y1 + 2 * (0.002372 + (-0.002372)) * y12 + 2 * ((-0.002372) + 0.002372) * y23 + 2 * (0.002372 +
  (-0.002372)) * y34 + 2 * ((-0.002372) + 0.002372) * y41 + ((-0.034749) + (-1.030425) + 0.072849 +
  0.176057) < 0) := by ox_n0
theorem nliOx3q1h_n1_i8 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2
  ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 /
  2) - bump (y4 / 2)) + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + (-0.09152) * y1 + 0.002372 * (y2 + y3 +
  y5 + y6) + (-0.034749) > 0) := by ox_c252H bern_nliOx3q1h_n1_i8
theorem nliOx3q1h_n2_i8 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2
  ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2
  * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1
  y2 y3 y4 y5 y6 + 0.347659 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + (-1.030425) > 0) := by ox_c
  close_Q_H bern_nliOx3q1h_n2_i8
theorem nliOx3q1h_n3_i8 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2
  ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2
  * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1
  y2 y3 y4 y5 y6 + (-0.105208) * y1 + 0.002372 * (y2 + y3 + y5 + y6) + 0.072849 > 0) := by ox_c
  close_Q_H bern_nliOx3q1h_n3_i8
theorem nliOx3q1h_n4_i8 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2
  ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 *
  dihY y1 y2 y3 y4 y5 y6 + (-0.150931) * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + 0.176057 > 0) :=
  by ox_c close_Q_H bern_nliOx3q1h_n4_i8
theorem nliOx3q1h_n0_i9 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.129913 + (0.340765 + (-0.094917) + (-0.150931) + (-0.094917))
  * y1 + 2 * (0.002372 + (-0.002372)) * y12 + 2 * ((-0.002372) + 0.002372) * y23 + 2 * (0.002372 +
  (-0.002372)) * y34 + 2 * ((-0.002372) + 0.002372) * y41 + ((-1.124108) + 0.084866 + 0.138108 +
  0.084866) < 0) := by ox_n0
theorem nliOx3q1h_n1_i9 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2
  ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 /
  2) - bump (y4 / 2)) + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + 0.340765 * y1 + 0.002372 * (y2 + y3 + y5
  + y6) + (-1.124108) > 0) := by ox_c252H bern_nliOx3q1h_n1_i9
theorem nliOx3q1h_n2_i9 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2
  ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2
  * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1
  y2 y3 y4 y5 y6 + (-0.094917) * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + 0.084866 > 0) := by ox_c
  close_Q_H bern_nliOx3q1h_n2_i9
theorem nliOx3q1h_n3_i9 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2
  ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 *
  dihY y1 y2 y3 y4 y5 y6 + (-0.150931) * y1 + 0.002372 * (y2 + y3 + y5 + y6) + 0.138108 > 0) := by
  ox_c close_Q_H bern_nliOx3q1h_n3_i9
theorem nliOx3q1h_n4_i9 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2
  ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2
  * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1
  y2 y3 y4 y5 y6 + (-0.094917) * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + 0.084866 > 0) := by ox_c
  close_Q_H bern_nliOx3q1h_n4_i9
theorem nliOx3q1h_n0_i10 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.129913 + ((-0.09152) + 0.291645 + (-0.105208) + (-0.094917))
  * y1 + 2 * (0.002372 + (-0.002372)) * y12 + 2 * ((-0.002372) + 0.002372) * y23 + 2 * (0.002372 +
  (-0.002372)) * y34 + 2 * ((-0.002372) + 0.002372) * y41 + ((-0.034749) + (-0.939234) + 0.072849 +
  0.084866) < 0) := by ox_n0
theorem nliOx3q1h_n1_i10 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + (-0.09152) * y1 + 0.002372 * (y2 +
  y3 + y5 + y6) + (-0.034749) > 0) := by ox_c252H bern_nliOx3q1h_n1_i10
theorem nliOx3q1h_n2_i10 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤
  y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.129913 * dihY y1 y2 y3 y4 y5 y6 + 0.291645 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) +
  (-0.939234) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i10
theorem nliOx3q1h_n3_i10 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY
  y1 y2 y3 y4 y5 y6 + (-0.105208) * y1 + 0.002372 * (y2 + y3 + y5 + y6) + 0.072849 > 0) := by ox_c
  close_Q_H bern_nliOx3q1h_n3_i10
theorem nliOx3q1h_n4_i10 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY
  y1 y2 y3 y4 y5 y6 + (-0.094917) * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + 0.084866 > 0) := by
  ox_c close_Q_H bern_nliOx3q1h_n4_i10
theorem nliOx3q1h_n0_i11 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤
  y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤
  y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.128506 + (0.290371 + (-0.070878) + (-0.097658) +
  (-0.121835)) * y1 + 2 * (0.003287 + (-0.003287)) * y12 + 2 * ((-0.003287) + 0.003287) * y23 + 2 *
  (0.003287 + (-0.003287)) * y34 + 2 * ((-0.003287) + 0.003287) * y41 + ((-1.026581) + 0.033394 +
  0.050047 + 0.13571) < 0) := by ox_n0
theorem nliOx3q1h_n1_i11 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + 0.290371 * y1 + 0.003287 * (y2 +
  y3 + y5 + y6) + (-1.026581) > 0) := by ox_c252H bern_nliOx3q1h_n1_i11
theorem nliOx3q1h_n2_i11 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5
  ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 *
  dihY y1 y2 y3 y4 y5 y6 + (-0.070878) * y1 + (-0.003287) * (y2 + y3 + y5 + y6) + 0.033394 > 0) :=
  by ox_c close_Q_H bern_nliOx3q1h_n2_i11
theorem nliOx3q1h_n3_i11 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5
  ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 *
  dihY y1 y2 y3 y4 y5 y6 + (-0.097658) * y1 + 0.003287 * (y2 + y3 + y5 + y6) + 0.050047 > 0) := by
  ox_c close_Q_H bern_nliOx3q1h_n3_i11
theorem nliOx3q1h_n4_i11 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus
  + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6
  lmfun + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + (-0.121835) * y1 + (-0.003287) * (y2 + y3 + y5 + y6) +
  0.13571 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i11
theorem nliOx3q1h_n0_i12 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤
  y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤
  y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.128506 + (0.263591 + (-0.070878) + (-0.121835) +
  (-0.070878)) * y1 + 2 * (0.003287 + (-0.003287)) * y12 + 2 * ((-0.003287) + 0.003287) * y23 + 2 *
  (0.003287 + (-0.003287)) * y34 + 2 * ((-0.003287) + 0.003287) * y41 + ((-0.957343) + 0.033394 +
  0.083125 + 0.033394) < 0) := by ox_n0
theorem nliOx3q1h_n1_i12 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + 0.263591 * y1 + 0.003287 * (y2 +
  y3 + y5 + y6) + (-0.957343) > 0) := by ox_c252H bern_nliOx3q1h_n1_i12
theorem nliOx3q1h_n2_i12 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5
  ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 *
  dihY y1 y2 y3 y4 y5 y6 + (-0.070878) * y1 + (-0.003287) * (y2 + y3 + y5 + y6) + 0.033394 > 0) :=
  by ox_c close_Q_H bern_nliOx3q1h_n2_i12
theorem nliOx3q1h_n3_i12 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus
  + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6
  lmfun + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + (-0.121835) * y1 + 0.003287 * (y2 + y3 + y5 + y6) +
  0.083125 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i12
theorem nliOx3q1h_n4_i12 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) →
  (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.128506 * dihY y1 y2 y3 y4 y5 y6 + (-0.070878) * y1 + (-0.003287) * (y2 + y3 + y5 + y6) +
  0.033394 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i12
theorem nliOx3q1h_n0_i13 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤
  y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤
  y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.128506 + ((-0.066254) + 0.234791 + (-0.097658) +
  (-0.070878)) * y1 + 2 * (0.003287 + (-0.003287)) * y12 + 2 * ((-0.003287) + 0.003287) * y23 + 2 *
  (0.003287 + (-0.003287)) * y34 + 2 * ((-0.003287) + 0.003287) * y41 + ((-0.104563) + (-0.786309) +
  0.050047 + 0.033394) < 0) := by ox_n0
theorem nliOx3q1h_n1_i13 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + (-0.066254) * y1 + 0.003287 * (y2
  + y3 + y5 + y6) + (-0.104563) > 0) := by ox_c252H bern_nliOx3q1h_n1_i13
theorem nliOx3q1h_n2_i13 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus
  + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6
  lmfun + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + 0.234791 * y1 + (-0.003287) * (y2 + y3 + y5 + y6) +
  (-0.786309) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i13
theorem nliOx3q1h_n3_i13 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) →
  (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.128506 * dihY y1 y2 y3 y4 y5 y6 + (-0.097658) * y1 + 0.003287 * (y2 + y3 + y5 + y6) + 0.050047 >
  0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i13
theorem nliOx3q1h_n4_i13 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) →
  (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.128506 * dihY y1 y2 y3 y4 y5 y6 + (-0.070878) * y1 + (-0.003287) * (y2 + y3 + y5 + y6) +
  0.033394 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i13
theorem nliOx3q1h_n0_i14 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤
  y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤
  y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.127166 + ((-0.07331) + 0.23984 + (-0.096981) +
  (-0.069548)) * y1 + 2 * (0.003788 + (-0.003788)) * y12 + 2 * ((-0.003788) + 0.003788) * y23 + 2 *
  (0.003788 + (-0.003788)) * y34 + 2 * ((-0.003788) + 0.003788) * y41 + ((-0.105909) + (-0.767737) +
  0.04248 + 0.032155) < 0) := by ox_n0
theorem nliOx3q1h_n1_i14 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤
  y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 +
  (bump (y1 / 2) - bump (y4 / 2)) + 0.127166 * dihY y1 y2 y3 y4 y5 y6 + (-0.07331) * y1 + 0.003788 *
  (y2 + y3 + y5 + y6) + (-0.105909) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  obtain ⟨hc, hp, hml, hmh, _, _⟩ := ox_lin_env
  refine ox_eq_H false false ⟨(63583 : Int), 499999⟩ ⟨(-7331 : Int), 99999⟩ ⟨(947 : Int), 249999⟩
    ⟨(-105909 : Int), 999999⟩ _ _ _ _ y1 y2 y3 y4 y5 y6 (by ox_qr) (by ox_qr) (by ox_qr) (by ox_qr)
    ?_
  exact master_H_pos_258_H bern_nliOx3q1h_n1_i14
    (by simp only [vec6, qrToQ_eq_div]; constructor <;> linarith)
    (ox_wing_mem h2l h2h) (ox_wing_mem h3l h3h)
    (by simp only [vec6, qrToQ_eq_div]; constructor <;> linarith)
    (ox_wing_mem h5l h5h) (ox_wing_mem h6l h6h)
theorem nliOx3q1h_n2_i14 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) →
  (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.127166 * dihY y1 y2 y3 y4 y5 y6 + 0.23984 * y1 + (-0.003788) * (y2 + y3 + y5 + y6) + (-0.767737)
  > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i14
theorem nliOx3q1h_n3_i14 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) →
  (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.127166 * dihY y1 y2 y3 y4 y5 y6 + (-0.096981) * y1 + 0.003788 * (y2 + y3 + y5 + y6) + 0.04248 >
  0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i14
theorem nliOx3q1h_n4_i14 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) →
  (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.127166 * dihY y1 y2 y3 y4 y5 y6 + (-0.069548) * y1 + (-0.003788) * (y2 + y3 + y5 + y6) +
  0.032155 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i14
theorem nliOx3q1h_n0_i15 : (∀ y1 y12 y23 y34 y41 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 *
  hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 *
  hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.126777 + ((-0.053069) + 0.196466 +
  (-0.093532) + (-0.049865)) * y1 + 2 * (0.003525 + (-0.003525)) * y12 + 2 * ((-0.003525) +
  0.003525) * y23 + 2 * (0.003525 + (-0.003525)) * y34 + 2 * ((-0.003525) + 0.003525) * y41 +
  ((-0.142652) + (-0.667227) + 0.035622 + (-0.022307)) < 0) := by ox_n0
theorem nliOx3q1h_n1_i15 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 *
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (h0 +
  hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.126777 * dihY y1 y2 y3 y4 y5 y6 + (-0.053069) *
  y1 + 0.003525 * (y2 + y3 + y5 + y6) + (-0.142652) > 0) := by ox_c252H bern_nliOx3q1h_n1_i15
theorem nliOx3q1h_n2_i15 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 *
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus
  / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun + 0.126777 * dihY y1 y2 y3 y4 y5 y6 + 0.196466 * y1 + (-0.003525) * (y2 + y3 + y5 +
  y6) + (-0.667227) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i15
theorem nliOx3q1h_n3_i15 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 *
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus
  / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun + 0.126777 * dihY y1 y2 y3 y4 y5 y6 + (-0.093532) * y1 + 0.003525 * (y2 + y3 + y5 +
  y6) + 0.035622 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i15
theorem nliOx3q1h_n4_i15 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 *
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus
  / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun + 0.126777 * dihY y1 y2 y3 y4 y5 y6 + (-0.049865) * y1 + (-0.003525) * (y2 + y3 +
  y5 + y6) + (-0.022307) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i15
theorem nliOx3q1h_n0_i16 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤
  (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.014413)
  + (-0.014413) + (-0.02241)) * y1 + 2 * (0.060747 + (-0.060747)) * y12 + 2 * ((-0.060747) +
  0.060747) * y23 + 2 * (0.060747 + (-0.060747)) * y34 + 2 * ((-0.060747) + 0.060747) * y41 +
  ((-0.530637) + 0.594377 + (-0.377571) + 0.608509) < 0) := by ox_n0
theorem nliOx3q1h_n1_i16 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤
  (h0 + hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 +
  0.051237 * y1 + 0.060747 * (y2 + y3 + y5 + y6) + (-0.530637) > 0) := by ox_c close_H_HH_neg
  bern_nliOx3q1h_n1_i16
theorem nliOx3q1h_n2_i16 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 +
  y3 + y5 + y6) + 0.594377 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i16
theorem nliOx3q1h_n3_i16 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.060747 * (y2 + y3
  + y5 + y6) + (-0.377571) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i16
theorem nliOx3q1h_n4_i16 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 /
  4) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 *
  hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) *
  y1 + (-0.060747) * (y2 + y3 + y5 + y6) + 0.608509 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i16
theorem nliOx3q1h_n0_i17 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤
  (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.014413)
  + (-0.02241) + (-0.014413)) * y1 + 2 * (0.060747 + (-0.060747)) * y12 + 2 * ((-0.060747) +
  0.060747) * y23 + 2 * (0.060747 + (-0.060747)) * y34 + 2 * ((-0.060747) + 0.060747) * y41 +
  ((-0.530636) + 0.594377 + (-0.36344) + 0.594377) < 0) := by ox_n0
theorem nliOx3q1h_n1_i17 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤
  (h0 + hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 +
  0.051237 * y1 + 0.060747 * (y2 + y3 + y5 + y6) + (-0.530636) > 0) := by ox_c close_H_HH_neg
  bern_nliOx3q1h_n1_i17
theorem nliOx3q1h_n2_i17 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 +
  y3 + y5 + y6) + 0.594377 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i17
theorem nliOx3q1h_n3_i17 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 /
  4) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 *
  hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) *
  y1 + 0.060747 * (y2 + y3 + y5 + y6) + (-0.36344) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i17
theorem nliOx3q1h_n4_i17 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 +
  y3 + y5 + y6) + 0.594377 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i17
theorem nliOx3q1h_n0_i18 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤
  (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.02241) +
  (-0.014413) + (-0.014413)) * y1 + 2 * (0.060747 + (-0.060747)) * y12 + 2 * ((-0.060747) +
  0.060747) * y23 + 2 * (0.060747 + (-0.060747)) * y34 + 2 * ((-0.060747) + 0.060747) * y41 +
  ((-0.530637) + 0.608509 + (-0.377571) + 0.594377) < 0) := by ox_n0
theorem nliOx3q1h_n1_i18 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤
  (h0 + hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 +
  0.051237 * y1 + 0.060747 * (y2 + y3 + y5 + y6) + (-0.530637) > 0) := by ox_c close_H_HH_neg
  bern_nliOx3q1h_n1_i18
theorem nliOx3q1h_n2_i18 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 /
  4) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 *
  hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) *
  y1 + (-0.060747) * (y2 + y3 + y5 + y6) + 0.608509 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i18
theorem nliOx3q1h_n3_i18 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.060747 * (y2 + y3
  + y5 + y6) + (-0.377571) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i18
theorem nliOx3q1h_n4_i18 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 +
  y3 + y5 + y6) + 0.594377 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i18
theorem nliOx3q1h_n0_i19 : (∀ y1 y12 y23 y34 y41 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 *
  h0 / 2 + 3 * hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤
  y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.036939) + (0.050064
  + (-0.016688) + (-0.016688) + (-0.016688)) * y1 + 2 * ((-0.057593) + 0.057593) * y12 + 2 *
  (0.057593 + (-0.057593)) * y23 + 2 * ((-0.057593) + (-0.057593)) * y34 + 2 * ((-0.057593) +
  (-0.057593)) * y41 + (0.397884 + (-0.362427) + 0.559062 + 0.559062) < 0) := by ox_n0
theorem nliOx3q1h_n1_i19 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 *
  h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤
  y4 → y4 ≤ (h0 + hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy
  y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.036939) * dihY y1 y2 y3 y4 y5
  y6 + 0.050064 * y1 + (-0.057593) * (y2 + y3 + y5 + y6) + 0.397884 > 0) := by ox_c close_H_HH_neg
  bern_nliOx3q1h_n1_i19
theorem nliOx3q1h_n2_i19 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 *
  h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 →
  y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 +
  0.057593 * (y2 + y3 + y5 + y6) + (-0.362427) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i19
theorem nliOx3q1h_n3_i19 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 *
  h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 →
  y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 +
  (-0.057593) * (y2 + y3 + y5 + y6) + 0.559062 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i19
theorem nliOx3q1h_n4_i19 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 *
  h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 →
  y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 +
  (-0.057593) * (y2 + y3 + y5 + y6) + 0.559062 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i19
theorem nliOx3q1h_n0_i20 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤
  (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.049823) + (0.047052 +
  (-0.015684) + (-0.015684) + (-0.015684)) * y1 + 2 * ((-0.061687) + 0.061687) * y12 + 2 * (0.061687
  + (-0.061687)) * y23 + 2 * ((-0.061687) + 0.061687) * y34 + 2 * (0.061687 + (-0.061687)) * y41 +
  (0.463622 + (-0.379191) + 0.607807 + (-0.379191)) < 0) := by ox_n0
theorem nliOx3q1h_n1_i20 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (3 * h0 / 2 + 1 * hplus
  / 2) ≤ y4 → y4 ≤ (h0 + hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.049823) * dihY y1
  y2 y3 y4 y5 y6 + 0.047052 * y1 + (-0.061687) * (y2 + y3 + y5 + y6) + 0.463622 > 0) := by ox_c
  close_H_HH_neg bern_nliOx3q1h_n1_i20
theorem nliOx3q1h_n2_i20 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.049823) * dihY y1 y2 y3 y4 y5 y6 + (-0.015684) * y1 + 0.061687 * (y2 +
  y3 + y5 + y6) + (-0.379191) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i20
theorem nliOx3q1h_n3_i20 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.049823) * dihY y1 y2 y3 y4 y5 y6 + (-0.015684) * y1 + (-0.061687) * (y2
  + y3 + y5 + y6) + 0.607807 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i20
theorem nliOx3q1h_n4_i20 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.049823) * dihY y1 y2 y3 y4 y5 y6 + (-0.015684) * y1 + 0.061687 * (y2 +
  y3 + y5 + y6) + (-0.379191) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i20
theorem nliOx3q1h_n0_i21 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤
  (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.053582) + (0.049452 +
  (-0.013853) + (-0.020791) + (-0.013853)) * y1 + 2 * ((-0.06302) + 0.06302) * y12 + 2 * (0.06302 +
  (-0.06302)) * y23 + 2 * ((-0.06302) + (-0.062897)) * y34 + 2 * ((-0.062897) + (-0.06302)) * y41 +
  (0.475514 + (-0.389234) + 0.637132 + 0.618101) < 0) := by ox_n0
theorem nliOx3q1h_n1_i21 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (3
  * h0 / 2 + 1 * hplus / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.053582) * dihY y1
  y2 y3 y4 y5 y6 + 0.049452 * y1 + (-0.06302) * (y2 + y3 + y5 + y6) + 0.475514 > 0) := by ox_c
  close_H_HH_neg bern_nliOx3q1h_n1_i21
theorem nliOx3q1h_n2_i21 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.053582) * dihY y1 y2 y3 y4 y5 y6 + (-0.013853) * y1 + 0.06302 * (y2 +
  y3 + y5 + y6) + (-0.389234) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i21
theorem nliOx3q1h_n3_i21 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.053582) * dihY y1 y2 y3 y4 y5 y6 + (-0.020791) * y1 + (-0.06302) * (y2
  + y3 + y5 + y6) + 0.637132 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i21
theorem nliOx3q1h_n4_i21 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.053582) * dihY y1 y2 y3 y4 y5 y6 + (-0.013853) * y1 + (-0.062897) * (y2
  + y3 + y5 + y6) + 0.618101 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i21
theorem nliOx3q1h_n0_i22 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y12
  → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41
  → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.066935) + (0.079693 + (-0.021495) + (-0.021495) +
  (-0.036704)) * y1 + 2 * (0.066241 + (-0.066241)) * y12 + 2 * ((-0.066241) + 0.066241) * y23 + 2 *
  (0.066241 + (-0.066241)) * y34 + 2 * ((-0.066241) + 0.066241) * y41 + ((-0.605497) + 0.685308 +
  (-0.374549) + 0.715304) < 0) := by ox_n0
theorem nliOx3q1h_n1_i22 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + 0.079693 * y1 + 0.066241 * (y2
  + y3 + y5 + y6) + (-0.605497) > 0) := by ox_c close_H_HH_neg bern_nliOx3q1h_n1_i22
theorem nliOx3q1h_n2_i22 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) *
  dihY y1 y2 y3 y4 y5 y6 + (-0.021495) * y1 + (-0.066241) * (y2 + y3 + y5 + y6) + 0.685308 > 0) :=
  by ox_c close_Q_H bern_nliOx3q1h_n2_i22
theorem nliOx3q1h_n3_i22 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) *
  dihY y1 y2 y3 y4 y5 y6 + (-0.021495) * y1 + 0.066241 * (y2 + y3 + y5 + y6) + (-0.374549) > 0) :=
  by ox_c close_Q_H bern_nliOx3q1h_n3_i22
theorem nliOx3q1h_n4_i22 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus +
  1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6
  lmfun + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + (-0.036704) * y1 + (-0.066241) * (y2 + y3 + y5 +
  y6) + 0.715304 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i22
theorem nliOx3q1h_n0_i23 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y12
  → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41
  → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.066935) + (0.028887 + (-0.021495) + 0.014102 +
  (-0.021495)) * y1 + 2 * (0.066241 + (-0.066241)) * y12 + 2 * ((-0.066241) + 0.066241) * y23 + 2 *
  (0.066241 + (-0.066241)) * y34 + 2 * ((-0.066241) + 0.066241) * y41 + ((-0.477466) + 0.685308 +
  (-0.472584) + 0.685308) < 0) := by ox_n0
theorem nliOx3q1h_n1_i23 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + 0.028887 * y1 + 0.066241 * (y2
  + y3 + y5 + y6) + (-0.477466) > 0) := by ox_c close_H_HH_neg bern_nliOx3q1h_n1_i23
theorem nliOx3q1h_n2_i23 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) *
  dihY y1 y2 y3 y4 y5 y6 + (-0.021495) * y1 + (-0.066241) * (y2 + y3 + y5 + y6) + 0.685308 > 0) :=
  by ox_c close_Q_H bern_nliOx3q1h_n2_i23
theorem nliOx3q1h_n3_i23 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus +
  1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6
  lmfun + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + 0.014102 * y1 + 0.066241 * (y2 + y3 + y5 + y6) +
  (-0.472584) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i23
theorem nliOx3q1h_n4_i23 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2)
  ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + (-0.021495) * y1 + (-0.066241) * (y2 + y3 + y5 + y6) +
  0.685308 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i23
theorem nliOx3q1h_n0_i24 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y12
  → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41
  → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.066935) + (0.028887 + 0.014102 + (-0.021495) +
  (-0.021495)) * y1 + 2 * ((-0.066241) + 0.066241) * y12 + 2 * (0.066241 + (-0.066241)) * y23 + 2 *
  ((-0.066241) + 0.066241) * y34 + 2 * (0.066241 + (-0.066241)) * y41 + (0.582391 + (-0.472584) +
  0.685308 + (-0.374549)) < 0) := by ox_n0
theorem nliOx3q1h_n1_i24 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + 0.028887 * y1 + (-0.066241) *
  (y2 + y3 + y5 + y6) + 0.582391 > 0) := by ox_c close_H_HH_neg bern_nliOx3q1h_n1_i24
theorem nliOx3q1h_n2_i24 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus +
  1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6
  lmfun + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + 0.014102 * y1 + 0.066241 * (y2 + y3 + y5 + y6) +
  (-0.472584) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i24
theorem nliOx3q1h_n3_i24 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2)
  ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + (-0.021495) * y1 + (-0.066241) * (y2 + y3 + y5 + y6) +
  0.685308 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i24
theorem nliOx3q1h_n4_i24 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2)
  ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + (-0.021495) * y1 + 0.066241 * (y2 + y3 + y5 + y6) +
  (-0.374549) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i24
theorem nliOx3q1h_n0_i25 : (∀ y1 y12 y23 y34 y41 : ℝ, (3 * h0 / 2 + 1 * hplus / 2) ≤ y1 → y1 ≤ (h0 +
  hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 *
  hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.070081) + (0.043025 + (-0.014342) +
  (-0.014342) + (-0.014342)) * y1 + 2 * (0.06775 + (-0.06775)) * y12 + 2 * ((-0.06775) + 0.06775) *
  y23 + 2 * (0.06775 + (-0.06775)) * y34 + 2 * ((-0.06775) + 0.06775) * y41 + ((-0.520998) +
  0.681778 + (-0.402228) + 0.681778) < 0) := by ox_n0
theorem nliOx3q1h_n1_i25 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 2 + 1 * hplus / 2) ≤ y1 → y1 ≤ (h0 +
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (2
  * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.070081) * dihY y1 y2 y3 y4 y5 y6 + 0.043025 *
  y1 + 0.06775 * (y2 + y3 + y5 + y6) + (-0.520998) > 0) := by ox_c close_H_HH_neg
  bern_nliOx3q1h_n1_i25
theorem nliOx3q1h_n2_i25 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 2 + 1 * hplus / 2) ≤ y1 → y1 ≤ (h0 +
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus
  / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun + (-0.070081) * dihY y1 y2 y3 y4 y5 y6 + (-0.014342) * y1 + (-0.06775) * (y2 + y3 +
  y5 + y6) + 0.681778 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i25
theorem nliOx3q1h_n3_i25 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 2 + 1 * hplus / 2) ≤ y1 → y1 ≤ (h0 +
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus
  / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun + (-0.070081) * dihY y1 y2 y3 y4 y5 y6 + (-0.014342) * y1 + 0.06775 * (y2 + y3 + y5
  + y6) + (-0.402228) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i25
theorem nliOx3q1h_n4_i25 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 2 + 1 * hplus / 2) ≤ y1 → y1 ≤ (h0 +
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus
  / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun + (-0.070081) * dihY y1 y2 y3 y4 y5 y6 + (-0.014342) * y1 + (-0.06775) * (y2 + y3 +
  y5 + y6) + 0.681778 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i25
theorem nliOx3q1h_n0_i26 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 *
  hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.074623) + (0.079355 + (-0.023711) +
  (-0.023711) + (-0.031932)) * y1 + 2 * (0.068595 + (-0.068595)) * y12 + 2 * ((-0.068595) +
  0.068595) * y23 + 2 * (0.068595 + (-0.068595)) * y34 + 2 * ((-0.068595) + 0.068595) * y41 +
  ((-0.608613) + 0.719631 + (-0.37789) + 0.735738) < 0) := by ox_n0
theorem nliOx3q1h_n1_i26 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (2 *
  hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + 0.079355 *
  y1 + 0.068595 * (y2 + y3 + y5 + y6) + (-0.608613) > 0) := by ox_c close_H_HH_neg
  bern_nliOx3q1h_n1_i26
theorem nliOx3q1h_n2_i26 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2
  + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.023711) * y1 + (-0.068595) * (y2 + y3 + y5 +
  y6) + 0.719631 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i26
theorem nliOx3q1h_n3_i26 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2
  + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.023711) * y1 + 0.068595 * (y2 + y3 + y5 +
  y6) + (-0.37789) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i26
theorem nliOx3q1h_n4_i26 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 →
  y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.031932) * y1 +
  (-0.068595) * (y2 + y3 + y5 + y6) + 0.735738 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i26
theorem nliOx3q1h_n0_i27 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 *
  hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.074623) + (0.019702 + (-0.023711) +
  (-0.031932) + 0.035942) * y1 + 2 * ((-0.081204) + 0.081204) * y12 + 2 * (0.081204 + (-0.081204)) *
  y23 + 2 * ((-0.081204) + 0.081204) * y34 + 2 * (0.081204 + (-0.081204)) * y41 + (0.740105 +
  (-0.47876) + 0.836608 + (-0.629086)) < 0) := by ox_n0
theorem nliOx3q1h_n1_i27 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (2 *
  hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + 0.019702 *
  y1 + (-0.081204) * (y2 + y3 + y5 + y6) + 0.740105 > 0) := by ox_c close_H_HH_neg
  bern_nliOx3q1h_n1_i27
theorem nliOx3q1h_n2_i27 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2
  + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.023711) * y1 + 0.081204 * (y2 + y3 + y5 +
  y6) + (-0.47876) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i27
theorem nliOx3q1h_n3_i27 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 →
  y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.031932) * y1 +
  (-0.081204) * (y2 + y3 + y5 + y6) + 0.836608 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i27
theorem nliOx3q1h_n4_i27 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4
  + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + 0.035942 * y1 + 0.081204 * (y2 + y3 + y5 + y6) +
  (-0.629086) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i27
theorem nliOx3q1h_n0_i28 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 *
  hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.074623) + (0.019702 + (-0.031932) +
  (-0.023711) + 0.035942) * y1 + 2 * ((-0.068595) + 0.068595) * y12 + 2 * (0.068595 + (-0.068595)) *
  y23 + 2 * ((-0.068595) + 0.068595) * y34 + 2 * (0.068595 + (-0.068595)) * y41 + (0.639237 +
  (-0.361784) + 0.719631 + (-0.528217)) < 0) := by ox_n0
theorem nliOx3q1h_n1_i28 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (2 *
  hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + 0.019702 *
  y1 + (-0.068595) * (y2 + y3 + y5 + y6) + 0.639237 > 0) := by ox_c close_H_HH_neg
  bern_nliOx3q1h_n1_i28
theorem nliOx3q1h_n2_i28 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 →
  y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.031932) * y1 +
  0.068595 * (y2 + y3 + y5 + y6) + (-0.361784) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i28
theorem nliOx3q1h_n3_i28 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4
  + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.023711) * y1 + (-0.068595) * (y2 + y3 + y5 +
  y6) + 0.719631 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i28
theorem nliOx3q1h_n4_i28 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4
  + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + 0.035942 * y1 + 0.068595 * (y2 + y3 + y5 + y6) +
  (-0.528217) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i28
theorem nliOx3q1h_n0_i29 : (∀ y1 y12 y23 y34 y41 : ℝ, (7 * h0 / 4 + 1 * hplus / 4) ≤ y1 → y1 ≤ (3 *
  h0 / 2 + 1 * hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤
  y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.090009) + (0.04151 +
  (-0.013837) + (-0.013837) + (-0.013837)) * y1 + 2 * (0.073665 + (-0.073665)) * y12 + 2 *
  ((-0.073665) + 0.073665) * y23 + 2 * (0.073665 + (-0.073665)) * y34 + 2 * ((-0.073665) + 0.073665)
  * y41 + ((-0.523458) + 0.755879 + (-0.422755) + 0.755879) < 0) := by ox_n0
theorem nliOx3q1h_n1_i29 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (7 * h0 / 4 + 1 * hplus / 4) ≤ y1 → y1 ≤ (3 *
  h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * h0 /
  2 + 3 * hplus / 2) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 *
  hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.090009) *
  dihY y1 y2 y3 y4 y5 y6 + 0.04151 * y1 + 0.073665 * (y2 + y3 + y5 + y6) + (-0.523458) > 0) := by
  ox_c close_H_HH_neg bern_nliOx3q1h_n1_i29
theorem nliOx3q1h_n2_i29 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (7 * h0 / 4 + 1 * hplus / 4) ≤ y1 → y1 ≤ (3 *
  h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 →
  y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.090009) * dihY y1 y2 y3 y4 y5 y6 + (-0.013837) * y1 +
  (-0.073665) * (y2 + y3 + y5 + y6) + 0.755879 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i29
theorem nliOx3q1h_n3_i29 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (7 * h0 / 4 + 1 * hplus / 4) ≤ y1 → y1 ≤ (3 *
  h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 →
  y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.090009) * dihY y1 y2 y3 y4 y5 y6 + (-0.013837) * y1 +
  0.073665 * (y2 + y3 + y5 + y6) + (-0.422755) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i29
theorem nliOx3q1h_n4_i29 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (7 * h0 / 4 + 1 * hplus / 4) ≤ y1 → y1 ≤ (3 *
  h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 →
  y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.090009) * dihY y1 y2 y3 y4 y5 y6 + (-0.013837) * y1 +
  (-0.073665) * (y2 + y3 + y5 + y6) + 0.755879 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i29
theorem nliOx3q1h_n0_i30 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (7 * h0 / 4 + 1 * hplus /
  4) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 *
  hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.17025) + (0.094709 + (-0.021455) +
  0.009749 + (-0.021455)) * y1 + 2 * (0.098535 + (-0.098535)) * y12 + 2 * ((-0.098535) + 0.098535) *
  y23 + 2 * (0.098535 + (-0.098535)) * y34 + 2 * ((-0.098535) + 0.098535) * y41 + ((-0.692034) +
  1.087114 + (-0.568591) + 1.087114) < 0) := by ox_n0
theorem nliOx3q1h_n1_i30 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (7 * h0 / 4 + 1 * hplus /
  4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * h0 / 2 + 3 * hplus / 2) ≤
  y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy
  y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.17025) * dihY y1 y2 y3 y4 y5
  y6 + 0.094709 * y1 + 0.098535 * (y2 + y3 + y5 + y6) + (-0.692034) > 0) := by ox_c close_H_HH_neg
  bern_nliOx3q1h_n1_i30
theorem nliOx3q1h_n2_i30 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (7 * h0 / 4 + 1 * hplus /
  4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4
  + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.17025) * dihY y1 y2 y3 y4 y5 y6 + (-0.021455) * y1 + (-0.098535) * (y2 + y3 + y5 +
  y6) + 1.087114 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i30
theorem nliOx3q1h_n3_i30 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (7 * h0 / 4 + 1 * hplus /
  4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4
  + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.17025) * dihY y1 y2 y3 y4 y5 y6 + 0.009749 * y1 + 0.098535 * (y2 + y3 + y5 + y6) +
  (-0.568591) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i30
theorem nliOx3q1h_n4_i30 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (7 * h0 / 4 + 1 * hplus /
  4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4
  + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.17025) * dihY y1 y2 y3 y4 y5 y6 + (-0.021455) * y1 + (-0.098535) * (y2 + y3 + y5 +
  y6) + 1.087114 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i30
theorem nliOx3q1h_n0_i31 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 *
  hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.172166) + (0.09973 + 0.014169 +
  (-0.017353) + 0.014169) * y1 + 2 * ((-0.099785) + 0.099785) * y12 + 2 * (0.099785 + (-0.099785)) *
  y23 + 2 * ((-0.099785) + 0.099785) * y34 + 2 * (0.099785 + (-0.099785)) * y41 + (0.882284 +
  (-0.586728) + 1.0903 + (-0.586728)) < 0) := by ox_n0
theorem nliOx3q1h_n1_i31 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (1 *
  h0 / 2 + 3 * hplus / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy
  y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.172166) * dihY y1 y2 y3 y4 y5
  y6 + 0.09973 * y1 + (-0.099785) * (y2 + y3 + y5 + y6) + 0.882284 > 0) := by ox_c close_H_HH_neg
  bern_nliOx3q1h_n1_i31
theorem nliOx3q1h_n2_i31 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4
  + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.172166) * dihY y1 y2 y3 y4 y5 y6 + 0.014169 * y1 + 0.099785 * (y2 + y3 + y5 + y6) +
  (-0.586728) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i31
theorem nliOx3q1h_n3_i31 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4
  + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.172166) * dihY y1 y2 y3 y4 y5 y6 + (-0.017353) * y1 + (-0.099785) * (y2 + y3 + y5 +
  y6) + 1.0903 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i31
theorem nliOx3q1h_n4_i31 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4
  + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.172166) * dihY y1 y2 y3 y4 y5 y6 + 0.014169 * y1 + 0.099785 * (y2 + y3 + y5 + y6) +
  (-0.586728) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i31
theorem nliOx3q1h_n0_i32 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y12
  → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41
  → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.084789) + (0.039845 + (-0.013282) + (-0.013282) +
  (-0.013282)) * y1 + 2 * ((-0.071708) + (-0.071708)) * y12 + 2 * ((-0.071708) + (-0.071708)) * y23
  + 2 * ((-0.071708) + 0.071708) * y34 + 2 * (0.071708 + (-0.071708)) * y41 + (0.632521 + 0.731624 +
  0.731624 + (-0.415701)) < 0) := by ox_n0
theorem nliOx3q1h_n1_i32 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (h0 + hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + (-0.084789) * dihY y1 y2 y3 y4 y5 y6 + 0.039845 * y1 + (-0.071708) *
  (y2 + y3 + y5 + y6) + 0.632521 > 0) := by ox_c close_H_HH_neg bern_nliOx3q1h_n1_i32
theorem nliOx3q1h_n2_i32 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2)
  ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  (-0.084789) * dihY y1 y2 y3 y4 y5 y6 + (-0.013282) * y1 + (-0.071708) * (y2 + y3 + y5 + y6) +
  0.731624 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i32
theorem nliOx3q1h_n3_i32 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2)
  ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  (-0.084789) * dihY y1 y2 y3 y4 y5 y6 + (-0.013282) * y1 + (-0.071708) * (y2 + y3 + y5 + y6) +
  0.731624 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i32
theorem nliOx3q1h_n4_i32 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2)
  ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  (-0.084789) * dihY y1 y2 y3 y4 y5 y6 + (-0.013282) * y1 + 0.071708 * (y2 + y3 + y5 + y6) +
  (-0.415701) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i32
theorem nliOx3q1h_n0_i33 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.065103 + ((-0.052337) + 0.23854 + (-0.073933) + (-0.11227)) *
  y1 + 2 * ((-0.02292) + 0.02292) * y12 + 2 * (0.02292 + (-0.02292)) * y23 + 2 * ((-0.02292) +
  0.02292) * y34 + 2 * (0.02292 + (-0.02292)) * y41 + (0.191326 + (-0.867278) + 0.286871 +
  (-0.019974)) < 0) := by ox_n0
theorem nliOx3q1h_n1_i33 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.052337) * y1 + (-0.02292) *
  (y2 + y3 + y5 + y6) + 0.191326 > 0) := by ox_c close_H_HL bern_nliOx3q1h_n1_i33
theorem nliOx3q1h_n2_i33 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + 0.23854 * y1 + 0.02292 * (y2 + y3 + y5 + y6) + (-0.867278) > 0) := by ox_c
  close_Q_H bern_nliOx3q1h_n2_i33
theorem nliOx3q1h_n3_i33 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + (-0.073933) * y1 + (-0.02292) * (y2 + y3 + y5 + y6) + 0.286871 > 0) := by ox_c
  close_Q_H bern_nliOx3q1h_n3_i33
theorem nliOx3q1h_n4_i33 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤
  y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.11227) * y1 + 0.02292 * (y2 + y3 + y5 + y6) + (-0.019974)
  > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i33
theorem nliOx3q1h_n0_i34 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.065103 + ((-0.052337) + 0.23854 + (-0.11227) + (-0.073933)) *
  y1 + 2 * (0.02292 + (-0.02292)) * y12 + 2 * ((-0.02292) + 0.02292) * y23 + 2 * (0.02292 +
  (-0.02292)) * y34 + 2 * ((-0.02292) + 0.02292) * y41 + ((-0.17539) + (-0.500562) + (-0.019974) +
  0.286871) < 0) := by ox_n0
theorem nliOx3q1h_n1_i34 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.052337) * y1 + 0.02292 * (y2 +
  y3 + y5 + y6) + (-0.17539) > 0) := by ox_c close_H_HL bern_nliOx3q1h_n1_i34
theorem nliOx3q1h_n2_i34 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + 0.23854 * y1 + (-0.02292) * (y2 + y3 + y5 + y6) + (-0.500562) > 0) := by ox_c
  close_Q_H bern_nliOx3q1h_n2_i34
theorem nliOx3q1h_n3_i34 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤
  y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.11227) * y1 + 0.02292 * (y2 + y3 + y5 + y6) + (-0.019974)
  > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i34
theorem nliOx3q1h_n4_i34 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + (-0.073933) * y1 + (-0.02292) * (y2 + y3 + y5 + y6) + 0.286871 > 0) := by ox_c
  close_Q_H bern_nliOx3q1h_n4_i34
theorem nliOx3q1h_n0_i35 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.065103 + ((-0.052337) + (-0.11227) + 0.23854 + (-0.073933)) *
  y1 + 2 * (0.02292 + (-0.02292)) * y12 + 2 * ((-0.02292) + 0.02292) * y23 + 2 * (0.02292 +
  (-0.02292)) * y34 + 2 * ((-0.02292) + 0.02292) * y41 + ((-0.175391) + 0.346743 + (-0.867278) +
  0.286871) < 0) := by ox_n0
theorem nliOx3q1h_n1_i35 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.052337) * y1 + 0.02292 * (y2 +
  y3 + y5 + y6) + (-0.175391) > 0) := by ox_c close_H_HL bern_nliOx3q1h_n1_i35
theorem nliOx3q1h_n2_i35 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤
  y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.11227) * y1 + (-0.02292) * (y2 + y3 + y5 + y6) + 0.346743
  > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i35
theorem nliOx3q1h_n3_i35 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + 0.23854 * y1 + 0.02292 * (y2 + y3 + y5 + y6) + (-0.867278) > 0) := by ox_c
  close_Q_H bern_nliOx3q1h_n3_i35
theorem nliOx3q1h_n4_i35 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + (-0.073933) * y1 + (-0.02292) * (y2 + y3 + y5 + y6) + 0.286871 > 0) := by ox_c
  close_Q_H bern_nliOx3q1h_n4_i35
theorem nliOx3q1h_n0_i36 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤
  y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤
  y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.062681 + ((-0.026929) + (-0.06441) + 0.176245 +
  (-0.084906)) * y1 + 2 * (0.023742 + (-0.023742)) * y12 + 2 * ((-0.023742) + 0.023742) * y23 + 2 *
  (0.023742 + (-0.023742)) * y34 + 2 * ((-0.023742) + 0.023742) * y41 + ((-0.242815) + 0.273568 +
  (-0.72849) + 0.3039) < 0) := by ox_n0
theorem nliOx3q1h_n1_i36 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5
  → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 +
  (bump (y1 / 2) - bump (y4 / 2)) + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.026929) * y1 + 0.023742
  * (y2 + y3 + y5 + y6) + (-0.242815) > 0) := by ox_c close_H_HL bern_nliOx3q1h_n1_i36
theorem nliOx3q1h_n2_i36 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5
  ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 *
  dihY y1 y2 y3 y4 y5 y6 + (-0.06441) * y1 + (-0.023742) * (y2 + y3 + y5 + y6) + 0.273568 > 0) := by
  ox_c close_Q_H bern_nliOx3q1h_n2_i36
theorem nliOx3q1h_n3_i36 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5
  ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 *
  dihY y1 y2 y3 y4 y5 y6 + 0.176245 * y1 + 0.023742 * (y2 + y3 + y5 + y6) + (-0.72849) > 0) := by
  ox_c close_Q_H bern_nliOx3q1h_n3_i36
theorem nliOx3q1h_n4_i36 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus
  + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6
  lmfun + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.084906) * y1 + (-0.023742) * (y2 + y3 + y5 + y6) +
  0.3039 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i36
theorem nliOx3q1h_n0_i37 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤
  y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤
  y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.062681 + ((-0.026929) + 0.176245 + (-0.084906) +
  (-0.06441)) * y1 + 2 * (0.023742 + (-0.023742)) * y12 + 2 * ((-0.023742) + 0.023742) * y23 + 2 *
  (0.023742 + (-0.023742)) * y34 + 2 * ((-0.023742) + 0.023742) * y41 + ((-0.242815) + (-0.348621) +
  (-0.075969) + 0.273568) < 0) := by ox_n0
theorem nliOx3q1h_n1_i37 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5
  → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 +
  (bump (y1 / 2) - bump (y4 / 2)) + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.026929) * y1 + 0.023742
  * (y2 + y3 + y5 + y6) + (-0.242815) > 0) := by ox_c close_H_HL bern_nliOx3q1h_n1_i37
theorem nliOx3q1h_n2_i37 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5
  ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 *
  dihY y1 y2 y3 y4 y5 y6 + 0.176245 * y1 + (-0.023742) * (y2 + y3 + y5 + y6) + (-0.348621) > 0) :=
  by ox_c close_Q_H bern_nliOx3q1h_n2_i37
theorem nliOx3q1h_n3_i37 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus
  + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6
  lmfun + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.084906) * y1 + 0.023742 * (y2 + y3 + y5 + y6) +
  (-0.075969) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i37
theorem nliOx3q1h_n4_i37 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) →
  (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.06441) * y1 + (-0.023742) * (y2 + y3 + y5 + y6) + 0.273568
  > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i37
theorem nliOx3q1h_n0_i38 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤
  y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤
  y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.062681 + ((-0.026929) + (-0.084906) + 0.176245 +
  (-0.06441)) * y1 + 2 * (0.023742 + (-0.023742)) * y12 + 2 * ((-0.023742) + 0.023742) * y23 + 2 *
  (0.023742 + (-0.023742)) * y34 + 2 * ((-0.023742) + 0.023742) * y41 + ((-0.242815) + 0.3039 +
  (-0.72849) + 0.273568) < 0) := by ox_n0
theorem nliOx3q1h_n1_i38 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5
  → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 +
  (bump (y1 / 2) - bump (y4 / 2)) + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.026929) * y1 + 0.023742
  * (y2 + y3 + y5 + y6) + (-0.242815) > 0) := by ox_c close_H_HL bern_nliOx3q1h_n1_i38
theorem nliOx3q1h_n2_i38 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus
  + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6
  lmfun + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.084906) * y1 + (-0.023742) * (y2 + y3 + y5 + y6) +
  0.3039 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i38
theorem nliOx3q1h_n3_i38 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) →
  (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.062681 * dihY y1 y2 y3 y4 y5 y6 + 0.176245 * y1 + 0.023742 * (y2 + y3 + y5 + y6) + (-0.72849) >
  0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i38
theorem nliOx3q1h_n4_i38 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) →
  (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.06441) * y1 + (-0.023742) * (y2 + y3 + y5 + y6) + 0.273568
  > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i38
theorem nliOx3q1h_n0_i39 : (∀ y1 y12 y23 y34 y41 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 *
  hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 *
  hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.061714 + ((-0.014502) + 0.134266 +
  (-0.059882) + (-0.059882)) * y1 + 2 * ((-0.02407) + 0.02407) * y12 + 2 * (0.02407 + (-0.02407)) *
  y23 + 2 * ((-0.02407) + (-0.02407)) * y34 + 2 * ((-0.02407) + (-0.02407)) * y41 + (0.104941 +
  (-0.631477) + 0.261947 + 0.261947) < 0) := by ox_n0
theorem nliOx3q1h_n1_i39 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 *
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2
  * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6
  lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.061714 * dihY y1 y2 y3 y4 y5 y6 + (-0.014502) * y1
  + (-0.02407) * (y2 + y3 + y5 + y6) + 0.104941 > 0) := by ox_c close_H_HL bern_nliOx3q1h_n1_i39
theorem nliOx3q1h_n2_i39 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 *
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus
  / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun + 0.061714 * dihY y1 y2 y3 y4 y5 y6 + 0.134266 * y1 + 0.02407 * (y2 + y3 + y5 + y6)
  + (-0.631477) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i39
theorem nliOx3q1h_n3_i39 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 *
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus
  / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun + 0.061714 * dihY y1 y2 y3 y4 y5 y6 + (-0.059882) * y1 + (-0.02407) * (y2 + y3 + y5
  + y6) + 0.261947 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i39
theorem nliOx3q1h_n4_i39 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 *
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus
  / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun + 0.061714 * dihY y1 y2 y3 y4 y5 y6 + (-0.059882) * y1 + (-0.02407) * (y2 + y3 + y5
  + y6) + 0.261947 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i39
theorem nliOx3q1h_n0_i40 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤
  (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.014413)
  + (-0.014413) + (-0.02241)) * y1 + 2 * (0.060747 + (-0.060747)) * y12 + 2 * ((-0.060747) +
  0.060747) * y23 + 2 * (0.060747 + (-0.060747)) * y34 + 2 * ((-0.060747) + 0.060747) * y41 +
  ((-0.530637) + 0.594377 + (-0.377571) + 0.608509) < 0) := by ox_n0
theorem nliOx3q1h_n1_i40 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4
  ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4
  y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + 0.051237
  * y1 + 0.060747 * (y2 + y3 + y5 + y6) + (-0.530637) > 0) := by ox_c close_H_HL
  bern_nliOx3q1h_n1_i40
theorem nliOx3q1h_n2_i40 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 +
  y3 + y5 + y6) + 0.594377 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i40
theorem nliOx3q1h_n3_i40 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.060747 * (y2 + y3
  + y5 + y6) + (-0.377571) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i40
theorem nliOx3q1h_n4_i40 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 /
  4) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 *
  hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) *
  y1 + (-0.060747) * (y2 + y3 + y5 + y6) + 0.608509 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i40
theorem nliOx3q1h_n0_i41 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤
  (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.014413)
  + (-0.02241) + (-0.014413)) * y1 + 2 * ((-0.073427) + 0.073427) * y12 + 2 * (0.073427 +
  (-0.073427)) * y23 + 2 * ((-0.073427) + 0.073427) * y34 + 2 * (0.073427 + (-0.073427)) * y41 +
  (0.542756 + (-0.479016) + 0.709954 + (-0.479016)) < 0) := by ox_n0
theorem nliOx3q1h_n1_i41 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4
  ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4
  y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + 0.051237
  * y1 + (-0.073427) * (y2 + y3 + y5 + y6) + 0.542756 > 0) := by ox_c close_H_HL
  bern_nliOx3q1h_n1_i41
theorem nliOx3q1h_n2_i41 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.073427 * (y2 + y3
  + y5 + y6) + (-0.479016) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i41
theorem nliOx3q1h_n3_i41 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 /
  4) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 *
  hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) *
  y1 + (-0.073427) * (y2 + y3 + y5 + y6) + 0.709954 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i41
theorem nliOx3q1h_n4_i41 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.073427 * (y2 + y3
  + y5 + y6) + (-0.479016) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i41
theorem nliOx3q1h_n0_i42 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤
  (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.02241) +
  (-0.014413) + (-0.014413)) * y1 + 2 * ((-0.060747) + 0.060747) * y12 + 2 * (0.060747 +
  (-0.060747)) * y23 + 2 * ((-0.060747) + 0.060747) * y34 + 2 * (0.060747 + (-0.060747)) * y41 +
  (0.44131200000000004 + (-0.36344) + 0.594377 + (-0.377571)) < 0) := by ox_n0
theorem nliOx3q1h_n1_i42 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4
  ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4
  y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + 0.051237
  * y1 + (-0.060747) * (y2 + y3 + y5 + y6) + 0.44131200000000004 > 0) := by ox_c close_H_HL
  bern_nliOx3q1h_n1_i42
theorem nliOx3q1h_n2_i42 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 /
  4) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 *
  hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) *
  y1 + 0.060747 * (y2 + y3 + y5 + y6) + (-0.36344) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i42
theorem nliOx3q1h_n3_i42 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 +
  y3 + y5 + y6) + 0.594377 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i42
theorem nliOx3q1h_n4_i42 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.060747 * (y2 + y3
  + y5 + y6) + (-0.377571) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i42
theorem nliOx3q1h_n0_i43 : (∀ y1 y12 y23 y34 y41 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 *
  h0 / 2 + 3 * hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤
  y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.036939) + (0.050064
  + (-0.016688) + (-0.016688) + (-0.016688)) * y1 + 2 * (0.057593 + (-0.057593)) * y12 + 2 *
  ((-0.057593) + 0.057593) * y23 + 2 * (0.057593 + (-0.057593)) * y34 + 2 * ((-0.057593) + 0.057593)
  * y41 + ((-0.523604) + 0.559062 + (-0.362427) + 0.559062) < 0) := by ox_n0
theorem nliOx3q1h_n1_i43 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 *
  h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 *
  hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.036939) * dihY y1
  y2 y3 y4 y5 y6 + 0.050064 * y1 + 0.057593 * (y2 + y3 + y5 + y6) + (-0.523604) > 0) := by ox_c
  close_H_HL bern_nliOx3q1h_n1_i43
theorem nliOx3q1h_n2_i43 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 *
  h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 →
  y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 +
  (-0.057593) * (y2 + y3 + y5 + y6) + 0.559062 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i43
theorem nliOx3q1h_n3_i43 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 *
  h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 →
  y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 +
  0.057593 * (y2 + y3 + y5 + y6) + (-0.362427) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i43
theorem nliOx3q1h_n4_i43 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 *
  h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 →
  y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 +
  (-0.057593) * (y2 + y3 + y5 + y6) + 0.559062 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i43
theorem nliOx3q1h_n0_i44 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤
  (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.177145) + (0.151334 + 0.041584 +
  0.00995 + 0.041584) * y1 + 2 * ((-0.103308) + 0.103308) * y12 + 2 * (0.103308 + (-0.103308)) * y23
  + 2 * ((-0.103308) + 0.103308) * y34 + 2 * (0.103308 + (-0.103308)) * y41 + (0.774954 +
  (-0.677721) + 1.057518 + (-0.677721)) < 0) := by ox_n0
theorem nliOx3q1h_n1_i44 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4
  ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4
  y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.177145) * dihY y1 y2 y3 y4 y5 y6 +
  0.151334 * y1 + (-0.103308) * (y2 + y3 + y5 + y6) + 0.774954 > 0) := by ox_c close_H_HL
  bern_nliOx3q1h_n1_i44
theorem nliOx3q1h_n2_i44 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.177145) * dihY y1 y2 y3 y4 y5 y6 + 0.041584 * y1 + 0.103308 * (y2 + y3
  + y5 + y6) + (-0.677721) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n2_i44
theorem nliOx3q1h_n3_i44 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.177145) * dihY y1 y2 y3 y4 y5 y6 + 0.00995 * y1 + (-0.103308) * (y2 +
  y3 + y5 + y6) + 1.057518 > 0) := by ox_c close_Q_H bern_nliOx3q1h_n3_i44
theorem nliOx3q1h_n4_i44 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.177145) * dihY y1 y2 y3 y4 y5 y6 + 0.041584 * y1 + 0.103308 * (y2 + y3
  + y5 + y6) + (-0.677721) > 0) := by ox_c close_Q_H bern_nliOx3q1h_n4_i44
theorem nliOx3q1h_n0_i45 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y12
  → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41
  → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.121189) + (0.06473 + (-0.016252) + (-0.022099) +
  (-0.016252)) * y1 + 2 * ((-0.084657) + 0.084657) * y12 + 2 * (0.084657 + (-0.084657)) * y23 + 2 *
  ((-0.084657) + 0.084657) * y34 + 2 * (0.084657 + (-0.084657)) * y41 + (0.741383 + (-0.45858) +
  0.911046 + (-0.45858)) < 0) := by ox_n0
theorem nliOx3q1h_n1_i45 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + (-0.121189) * dihY y1 y2 y3 y4 y5 y6 + 0.06473 * y1 + (-0.084657) *
  (y2 + y3 + y5 + y6) + 0.741383 > 0) := by ox_c close_H_HL bern_nliOx3q1h_n1_i45
theorem nliOx3q1h_n2_i45 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.121189) *
  dihY y1 y2 y3 y4 y5 y6 + (-0.016252) * y1 + 0.084657 * (y2 + y3 + y5 + y6) + (-0.45858) > 0) := by
  ox_c close_Q_H bern_nliOx3q1h_n2_i45
theorem nliOx3q1h_n3_i45 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.121189) *
  dihY y1 y2 y3 y4 y5 y6 + (-0.022099) * y1 + (-0.084657) * (y2 + y3 + y5 + y6) + 0.911046 > 0) :=
  by ox_c close_Q_H bern_nliOx3q1h_n3_i45
theorem nliOx3q1h_n4_i45 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.121189) *
  dihY y1 y2 y3 y4 y5 y6 + (-0.016252) * y1 + 0.084657 * (y2 + y3 + y5 + y6) + (-0.45858) > 0) := by
  ox_c close_Q_H bern_nliOx3q1h_n4_i45
/-- Top-level conjunction `nliOx3q1h : ox3q1hP25` (all 230/230 verbatim slices). -/
theorem nliOx3q1h : ox3q1hP25 := by
  unfold ox3q1hP25
  exact ⟨nliOx3q1h_n0_i0, nliOx3q1h_n1_i0, nliOx3q1h_n2_i0, nliOx3q1h_n3_i0, nliOx3q1h_n4_i0,
    nliOx3q1h_n0_i1, nliOx3q1h_n1_i1, nliOx3q1h_n2_i1, nliOx3q1h_n3_i1, nliOx3q1h_n4_i1,
    nliOx3q1h_n0_i2, nliOx3q1h_n1_i2, nliOx3q1h_n2_i2, nliOx3q1h_n3_i2, nliOx3q1h_n4_i2,
    nliOx3q1h_n0_i3, nliOx3q1h_n1_i3, nliOx3q1h_n2_i3, nliOx3q1h_n3_i3, nliOx3q1h_n4_i3,
    nliOx3q1h_n0_i4, nliOx3q1h_n1_i4, nliOx3q1h_n2_i4, nliOx3q1h_n3_i4, nliOx3q1h_n4_i4,
    nliOx3q1h_n0_i5, nliOx3q1h_n1_i5, nliOx3q1h_n2_i5, nliOx3q1h_n3_i5, nliOx3q1h_n4_i5,
    nliOx3q1h_n0_i6, nliOx3q1h_n1_i6, nliOx3q1h_n2_i6, nliOx3q1h_n3_i6, nliOx3q1h_n4_i6,
    nliOx3q1h_n0_i7, nliOx3q1h_n1_i7, nliOx3q1h_n2_i7, nliOx3q1h_n3_i7, nliOx3q1h_n4_i7,
    nliOx3q1h_n0_i8, nliOx3q1h_n1_i8, nliOx3q1h_n2_i8, nliOx3q1h_n3_i8, nliOx3q1h_n4_i8,
    nliOx3q1h_n0_i9, nliOx3q1h_n1_i9, nliOx3q1h_n2_i9, nliOx3q1h_n3_i9, nliOx3q1h_n4_i9,
    nliOx3q1h_n0_i10, nliOx3q1h_n1_i10, nliOx3q1h_n2_i10, nliOx3q1h_n3_i10, nliOx3q1h_n4_i10,
    nliOx3q1h_n0_i11, nliOx3q1h_n1_i11, nliOx3q1h_n2_i11, nliOx3q1h_n3_i11, nliOx3q1h_n4_i11,
    nliOx3q1h_n0_i12, nliOx3q1h_n1_i12, nliOx3q1h_n2_i12, nliOx3q1h_n3_i12, nliOx3q1h_n4_i12,
    nliOx3q1h_n0_i13, nliOx3q1h_n1_i13, nliOx3q1h_n2_i13, nliOx3q1h_n3_i13, nliOx3q1h_n4_i13,
    nliOx3q1h_n0_i14, nliOx3q1h_n1_i14, nliOx3q1h_n2_i14, nliOx3q1h_n3_i14, nliOx3q1h_n4_i14,
    nliOx3q1h_n0_i15, nliOx3q1h_n1_i15, nliOx3q1h_n2_i15, nliOx3q1h_n3_i15, nliOx3q1h_n4_i15,
    nliOx3q1h_n0_i16, nliOx3q1h_n1_i16, nliOx3q1h_n2_i16, nliOx3q1h_n3_i16, nliOx3q1h_n4_i16,
    nliOx3q1h_n0_i17, nliOx3q1h_n1_i17, nliOx3q1h_n2_i17, nliOx3q1h_n3_i17, nliOx3q1h_n4_i17,
    nliOx3q1h_n0_i18, nliOx3q1h_n1_i18, nliOx3q1h_n2_i18, nliOx3q1h_n3_i18, nliOx3q1h_n4_i18,
    nliOx3q1h_n0_i19, nliOx3q1h_n1_i19, nliOx3q1h_n2_i19, nliOx3q1h_n3_i19, nliOx3q1h_n4_i19,
    nliOx3q1h_n0_i20, nliOx3q1h_n1_i20, nliOx3q1h_n2_i20, nliOx3q1h_n3_i20, nliOx3q1h_n4_i20,
    nliOx3q1h_n0_i21, nliOx3q1h_n1_i21, nliOx3q1h_n2_i21, nliOx3q1h_n3_i21, nliOx3q1h_n4_i21,
    nliOx3q1h_n0_i22, nliOx3q1h_n1_i22, nliOx3q1h_n2_i22, nliOx3q1h_n3_i22, nliOx3q1h_n4_i22,
    nliOx3q1h_n0_i23, nliOx3q1h_n1_i23, nliOx3q1h_n2_i23, nliOx3q1h_n3_i23, nliOx3q1h_n4_i23,
    nliOx3q1h_n0_i24, nliOx3q1h_n1_i24, nliOx3q1h_n2_i24, nliOx3q1h_n3_i24, nliOx3q1h_n4_i24,
    nliOx3q1h_n0_i25, nliOx3q1h_n1_i25, nliOx3q1h_n2_i25, nliOx3q1h_n3_i25, nliOx3q1h_n4_i25,
    nliOx3q1h_n0_i26, nliOx3q1h_n1_i26, nliOx3q1h_n2_i26, nliOx3q1h_n3_i26, nliOx3q1h_n4_i26,
    nliOx3q1h_n0_i27, nliOx3q1h_n1_i27, nliOx3q1h_n2_i27, nliOx3q1h_n3_i27, nliOx3q1h_n4_i27,
    nliOx3q1h_n0_i28, nliOx3q1h_n1_i28, nliOx3q1h_n2_i28, nliOx3q1h_n3_i28, nliOx3q1h_n4_i28,
    nliOx3q1h_n0_i29, nliOx3q1h_n1_i29, nliOx3q1h_n2_i29, nliOx3q1h_n3_i29, nliOx3q1h_n4_i29,
    nliOx3q1h_n0_i30, nliOx3q1h_n1_i30, nliOx3q1h_n2_i30, nliOx3q1h_n3_i30, nliOx3q1h_n4_i30,
    nliOx3q1h_n0_i31, nliOx3q1h_n1_i31, nliOx3q1h_n2_i31, nliOx3q1h_n3_i31, nliOx3q1h_n4_i31,
    nliOx3q1h_n0_i32, nliOx3q1h_n1_i32, nliOx3q1h_n2_i32, nliOx3q1h_n3_i32, nliOx3q1h_n4_i32,
    nliOx3q1h_n0_i33, nliOx3q1h_n1_i33, nliOx3q1h_n2_i33, nliOx3q1h_n3_i33, nliOx3q1h_n4_i33,
    nliOx3q1h_n0_i34, nliOx3q1h_n1_i34, nliOx3q1h_n2_i34, nliOx3q1h_n3_i34, nliOx3q1h_n4_i34,
    nliOx3q1h_n0_i35, nliOx3q1h_n1_i35, nliOx3q1h_n2_i35, nliOx3q1h_n3_i35, nliOx3q1h_n4_i35,
    nliOx3q1h_n0_i36, nliOx3q1h_n1_i36, nliOx3q1h_n2_i36, nliOx3q1h_n3_i36, nliOx3q1h_n4_i36,
    nliOx3q1h_n0_i37, nliOx3q1h_n1_i37, nliOx3q1h_n2_i37, nliOx3q1h_n3_i37, nliOx3q1h_n4_i37,
    nliOx3q1h_n0_i38, nliOx3q1h_n1_i38, nliOx3q1h_n2_i38, nliOx3q1h_n3_i38, nliOx3q1h_n4_i38,
    nliOx3q1h_n0_i39, nliOx3q1h_n1_i39, nliOx3q1h_n2_i39, nliOx3q1h_n3_i39, nliOx3q1h_n4_i39,
    nliOx3q1h_n0_i40, nliOx3q1h_n1_i40, nliOx3q1h_n2_i40, nliOx3q1h_n3_i40, nliOx3q1h_n4_i40,
    nliOx3q1h_n0_i41, nliOx3q1h_n1_i41, nliOx3q1h_n2_i41, nliOx3q1h_n3_i41, nliOx3q1h_n4_i41,
    nliOx3q1h_n0_i42, nliOx3q1h_n1_i42, nliOx3q1h_n2_i42, nliOx3q1h_n3_i42, nliOx3q1h_n4_i42,
    nliOx3q1h_n0_i43, nliOx3q1h_n1_i43, nliOx3q1h_n2_i43, nliOx3q1h_n3_i43, nliOx3q1h_n4_i43,
    nliOx3q1h_n0_i44, nliOx3q1h_n1_i44, nliOx3q1h_n2_i44, nliOx3q1h_n3_i44, nliOx3q1h_n4_i44,
    nliOx3q1h_n0_i45, nliOx3q1h_n1_i45, nliOx3q1h_n2_i45, nliOx3q1h_n3_i45, nliOx3q1h_n4_i45⟩

end Kepler.Nli.OxCompact.Masters.CloseAll230
