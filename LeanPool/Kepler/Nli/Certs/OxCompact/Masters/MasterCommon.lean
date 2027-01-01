/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.PJet2Sound
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.M2DAnalytic56Sound
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.WingConcavSound
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.Bern2DSound
public import LeanPool.Kepler.Nli.Engines.FlatJet56.Sound

/-!
# Master Common

Kepler.Nli.OxCompact.Masters.MasterCommon — Shared Parametric Master Combinators.

Provides the small, zero-sorry glue theorems shared by the 4 Master Parametric
`OXLZLEZ` Theorems (`MasterM1..M4`):
1. `checkDerivRootB_congr_lmMask` — `checkDerivRootB` depends only on `lmMask` and `root`.
2. `oxDerivTarget_d4Full_mono_B` — `∂(√Δ · ∂F/∂y4)/∂B = 2·y1·y4 > 0`.
3. `oxDerivTarget_d2_mono_B_Bb` — `∂(√Δ · ∂F/∂y2)/∂B < 0` and `∂/∂Bb > 0` on `H_pos_252_H_d1`.
4. `oxDebt_pin_y4_sub` — pins `y4` down to any `y4_base ∈ [root.lo 3, x 3]`.
5. `oxGenFCfg_corner_pos_of_bern` — convex 2D endpoint + exact 7-corner `BernPoly` positivity.
6. `master_d2_regime_close` — universal 1-call closure for all 6 pure-`d2` smooth regimes!
-/

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact


/-- Compatibility alias: `(qrToQ q : ℝ) = (q.n : ℝ) / ((q.d : ℝ) + 1)`. -/
theorem qrToQ_eq_div (q : OxI.QR) :
    (qrToQ q : ℝ) = (q.n : ℝ) / ((q.d : ℝ) + 1) :=
  qrVal_eq_div q

/-- `qrToQ dZero = 0` in `ℝ`. -/
theorem qrToQ_dZero : (qrToQ dZero : ℝ) = 0 := by
  rw [qrToQ_eq_div]; dsimp [dZero]; norm_num

/-- `checkDerivRootB` depends ONLY on `cfg.lmMask` and `root`. -/
theorem checkDerivRootB_congr_lmMask {cfg1 cfg2 : OxDebtCfg} {root : CBox6}
    (hlm : cfg1.lmMask = cfg2.lmMask) :
    checkDerivRootB cfg1 root = checkDerivRootB cfg2 root := by
  unfold checkDerivRootB; simp only [hlm]

/-- Monotonicity of `oxDerivTarget .d4Full` in `cfg.cB`: coefficient is `+2 * x 0 * x 3 > 0`. -/
theorem oxDerivTarget_d4Full_mono_B {cfg0 cfg : OxDebtCfg} {x : Fin 6 → ℝ}
    (hg : cfg0.gHalf = cfg.gHalf) (hb : cfg0.hasBump = cfg.hasBump) (hlm : cfg0.lmMask = cfg.lmMask)
    (hB : (qrToQ cfg0.cB : ℝ) ≤ (qrToQ cfg.cB : ℝ))
    (hx0 : 0 < x 0) (hx3 : 0 < x 3)
    (hpos0 : 0 < oxDerivTarget .d4Full cfg0 x) :
    0 < oxDerivTarget .d4Full cfg x := by
  have hc_other : ∀ k : Fin 6, k ≠ 0 → oxDerivCoef cfg k x = oxDerivCoef cfg0 k x := by
    intro k hk; unfold oxDerivCoef; simp [hg, hlm, hk]
  have hc0 : oxDerivCoef cfg 0 x = oxDerivCoef cfg0 0 x + ((qrToQ cfg.cB : ℝ) - (qrToQ cfg0.cB : ℝ))
    := by
    have hqr : ∀ q : QR, (qrVal q : ℝ) = (qrToQ q : ℝ) := fun _ => rfl
    unfold oxDerivCoef; simp only [hg, hlm, ↓reduceIte, hqr]; ring
  have hdiff : oxDerivTarget .d4Full cfg x - oxDerivTarget .d4Full cfg0 x =
      2 * x 0 * x 3 * ((qrToQ cfg.cB : ℝ) - (qrToQ cfg0.cB : ℝ)) := by
    unfold oxDerivTarget oxDerivAlg4
    rw [hg, hb, hc0,
        hc_other 1 (by decide), hc_other 2 (by decide), hc_other 3 (by decide),
        hc_other 4 (by decide), hc_other 5 (by decide)]
    cases cfg.hasBump <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  have hnn : 0 ≤ 2 * x 0 * x 3 * ((qrToQ cfg.cB : ℝ) - (qrToQ cfg0.cB : ℝ)) := by
    have : 0 ≤ (qrToQ cfg.cB : ℝ) - (qrToQ cfg0.cB : ℝ) := by linarith
    positivity
  linarith

/-- Monotonicity of `oxDerivTarget .d2` in `cfg.cB` (decreasing!) and `cfg.cBb` (increasing!)
whenever `dXPartY 2 x > 0` and `upsX(x1^2, x0^2, x5^2) > 0`. -/
theorem oxDerivTarget_d2_mono_B_Bb {cfg0 cfg : OxDebtCfg} {x : Fin 6 → ℝ}
    (hg : cfg0.gHalf = cfg.gHalf) (hlm : cfg0.lmMask = cfg.lmMask)
    (hB : (qrToQ cfg.cB : ℝ) ≤ (qrToQ cfg0.cB : ℝ))
    (hBb : (qrToQ cfg0.cBb : ℝ) ≤ (qrToQ cfg.cBb : ℝ))
    (hx0 : 0 < x 0) (hx1 : 0 < x 1)
    (hUa : 0 < upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5))
    (hdx2 : 0 < dXPartY 2 x)
    (hpos0 : 0 < oxDerivTarget .d2 cfg0 x) :
    0 < oxDerivTarget .d2 cfg x := by
  have hc_other : ∀ k : Fin 6, k ≠ 0 → oxDerivCoef cfg k x = oxDerivCoef cfg0 k x := by
    intro k hk; unfold oxDerivCoef; simp [hg, hlm, hk]
  have hc0 : oxDerivCoef cfg 0 x = oxDerivCoef cfg0 0 x - ((qrToQ cfg0.cB : ℝ) - (qrToQ cfg.cB : ℝ))
    := by
    have hqr : ∀ q : QR, (qrVal q : ℝ) = (qrToQ q : ℝ) := fun _ => rfl
    unfold oxDerivCoef; simp only [hg, hlm, ↓reduceIte, hqr]; ring
  have hdiff : oxDerivTarget .d2 cfg x - oxDerivTarget .d2 cfg0 x =
      2 * x 0 * x 1 * dXPartY 2 x * (upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5))⁻¹ *
        ((qrToQ cfg0.cB : ℝ) - (qrToQ cfg.cB : ℝ)) +
      ((qrToQ cfg.cBb : ℝ) - (qrToQ cfg0.cBb : ℝ)) * Real.sqrt (deltaXY x) := by
    have hqr : ∀ q : QR, (qrVal q : ℝ) = (qrToQ q : ℝ) := fun _ => rfl
    unfold oxDerivTarget oxDerivAlg2
    rw [hg, hc0,
        hc_other 1 (by decide), hc_other 2 (by decide), hc_other 3 (by decide),
        hc_other 4 (by decide), hc_other 5 (by decide)]
    simp only [hqr]
    ring
  have h1 : 0 ≤ 2 * x 0 * x 1 * dXPartY 2 x * (upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5))⁻¹ *
      ((qrToQ cfg0.cB : ℝ) - (qrToQ cfg.cB : ℝ)) := by
    have : 0 ≤ (qrToQ cfg0.cB : ℝ) - (qrToQ cfg.cB : ℝ) := by linarith
    positivity
  have h2 : 0 ≤ ((qrToQ cfg.cBb : ℝ) - (qrToQ cfg0.cBb : ℝ)) * Real.sqrt (deltaXY x) := by
    have : 0 ≤ (qrToQ cfg.cBb : ℝ) - (qrToQ cfg0.cBb : ℝ) := by linarith
    exact mul_nonneg this (Real.sqrt_nonneg _)
  linarith

/-- Pin `y4` (`j = 3`) down to `y4_base` on the sub-box `y1 ∈ [a1, b1]`, `y4 ∈ [y4_base, root.hi
3]`,
reusing `Y4Mono.oxDebt_pin_y4` directly! -/
theorem oxDebt_pin_y4_sub (cfg : OxDebtCfg) (root : CBox6)
    (hroot : DerivRootCond cfg root) (hmask3 : cfg.lmMask 3 = false)
    (hd4 : ∀ x, (tBox root).mem x → 0 < oxDerivTarget .d4Full cfg x)
    (a1 b1 y4_base : QR)
    (ha1 : (qrToQ (root.lo 0) : ℝ) ≤ (qrToQ a1 : ℝ))
    (hb1 : (qrToQ b1 : ℝ) ≤ (qrToQ (root.hi 0) : ℝ))
    (hy4_lo : (qrToQ (root.lo 3) : ℝ) ≤ (qrToQ y4_base : ℝ))
    (hy4_hi : (qrToQ y4_base : ℝ) ≤ (qrToQ (root.hi 3) : ℝ))
    (hface : ∀ y, (tBox root).mem y →
      (qrToQ a1 : ℝ) ≤ y 0 → y 0 ≤ (qrToQ b1 : ℝ) →
      y 3 = (qrToQ y4_base : ℝ) → 0 < oxGenFCfg cfg y)
    {x : Fin 6 → ℝ} (hx : (tBox root).mem x)
    (hx0 : (qrToQ a1 : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ b1 : ℝ))
    (hx3 : (qrToQ y4_base : ℝ) ≤ x 3) :
    0 < oxGenFCfg cfg x := by
  let root' : CBox6 :=
    ⟨fun i => if i = 0 then a1 else if i = 3 then y4_base else root.lo i,
     fun i => if i = 0 then b1 else root.hi i⟩
  have hsub : ∀ y, (tBox root').mem y → (tBox root).mem y := by
    intro y hy i
    by_cases h0 : i = 0
    · subst h0; have h := hy 0; simp only [tBox, root', ↓reduceIte] at h ⊢
      exact ⟨le_trans ha1 h.1, le_trans h.2 hb1⟩
    · by_cases h3 : i = 3
      · subst h3; have h := hy 3; simp only [tBox, root', show (3 : Fin 6) ≠ 0 by decide,
        ↓reduceIte] at h ⊢
        exact ⟨le_trans hy4_lo h.1, h.2⟩
      · have h := hy i; simpa only [tBox, root', h0, h3, ↓reduceIte] using h
  have hroot' : DerivRootCond cfg root' :=
    { delta_ge50 := fun y hy => hroot.delta_ge50 y (hsub y hy)
      coord_pos  := fun y hy => hroot.coord_pos y (hsub y hy)
      coord_ge2  := fun y hy => hroot.coord_ge2 y (hsub y hy)
      lm_ok      := fun y hy => hroot.lm_ok y (hsub y hy) }
  have hface' : ∀ y, (tBox (pinLoBox root' 3)).mem y → 0 < oxGenFCfg cfg y := by
    intro y hy
    have hy0 := hy 0
    simp only [tBox, pinLoBox, root', show (0 : Fin 6) ≠ 3 by decide, ↓reduceIte] at hy0
    have hy3 := hy 3
    simp only [tBox, pinLoBox, root', show (3 : Fin 6) ≠ 0 by decide, ↓reduceIte] at hy3
    have hy3_eq : y 3 = (qrToQ y4_base : ℝ) := le_antisymm hy3.2 hy3.1
    have hy_root' : (tBox root').mem y := by
      intro i
      by_cases h3 : i = 3
      · subst h3; simp only [tBox, root', show (3 : Fin 6) ≠ 0 by decide, ↓reduceIte]
        rw [hy3_eq]; exact ⟨le_rfl, hy4_hi⟩
      · simpa only [tBox, pinLoBox, h3, ↓reduceIte] using hy i
    exact hface y (hsub y hy_root') hy0.1 hy0.2 hy3_eq
  have hx' : (tBox root').mem x := by
    intro i
    by_cases h0 : i = 0
    · subst h0; simp only [tBox, root', ↓reduceIte]; exact hx0
    · by_cases h3 : i = 3
      · subst h3; simp only [tBox, root', show (3 : Fin 6) ≠ 0 by decide, ↓reduceIte]; exact ⟨hx3,
        (hx 3).2⟩
      · simpa only [tBox, root', h0, h3, ↓reduceIte] using hx i
  exact oxDebt_pin_y4 cfg root' hroot' hmask3 (fun y hy => hd4 y (hsub y hy)) hface' x hx'

/-- Universal 7-corner positivity from the two endpoint 2D Master polynomials +
`checkSlice7Corners`. -/
theorem oxGenFCfg_corner_pos_of_bern
    (gHalf hasBump lm1 lm4 : Bool)
    (cdLo cdHi : QR) (pLo pHi : Fin 7 → Poly2D)
    (cB cA cBb cC a1 b1 a4 b4 : QR)
    (hbern : checkSlice7Corners cdLo cdHi pLo pHi hasBump cB cA cBb cC a1 b1 a4 b4 = true)
    (y1 y4 : ℝ)
    (hy1l : (qrToQ a1 : ℝ) ≤ y1) (hy1h : y1 ≤ (qrToQ b1 : ℝ))
    (hy4l : (qrToQ a4 : ℝ) ≤ y4) (hy4h : y4 ≤ (qrToQ b4 : ℝ))
    (hlo : ∀ k : Fin 7,
      let w := cornerWingsQR k
      evalPoly2D (pLo k) y1 y4 <
        oxGenFCfg (cornerOxCfg ⟨gHalf, lm1, lm4, cdLo, w.1, w.2.1, w.2.2.1, w.2.2.2, pLo k⟩)
          (cornerVec6 k y1 y4))
    (hhi : ∀ k : Fin 7,
      let w := cornerWingsQR k
      evalPoly2D (pHi k) y1 y4 <
        oxGenFCfg (cornerOxCfg ⟨gHalf, lm1, lm4, cdHi, w.1, w.2.1, w.2.2.1, w.2.2.2, pHi k⟩)
          (cornerVec6 k y1 y4)) :
    ∀ k : Fin 7,
      0 < oxGenFCfg ⟨gHalf, hasBump, vec6 lm1 true true lm4 true true, cB, cA, cBb, cC⟩ (cornerVec6
        k y1 y4) := by
  obtain ⟨_, _, t, ht0, ht1, hB_eq, hball⟩ := checkSlice7Corners_sound hbern
  intro k
  set w := cornerWingsQR k
  have h1 := hlo k
  have h2 := hhi k
  have hb := hball k y1 y4 hy1l hy1h hy4l hy4h
  dsimp only [w] at h1 h2 hb
  have hlin : oxGenFCfg ⟨gHalf, hasBump, vec6 lm1 true true lm4 true true, cB, cA, cBb, cC⟩
    (cornerVec6 k y1 y4) =
      (1 - t) * oxGenFCfg (cornerOxCfg ⟨gHalf, lm1, lm4, cdLo, w.1, w.2.1, w.2.2.1, w.2.2.2, pLo k⟩)
        (cornerVec6 k y1 y4)
      + t * oxGenFCfg (cornerOxCfg ⟨gHalf, lm1, lm4, cdHi, w.1, w.2.1, w.2.2.1, w.2.2.2, pHi k⟩)
        (cornerVec6 k y1 y4)
      + (if hasBump then bump (y1 / 2) - bump (y4 / 2) else 0)
      + (qrToQ cA : ℝ) * y1
      + (qrToQ cBb : ℝ) * ((qrToQ w.1 : ℝ) + (qrToQ w.2.1 : ℝ) + (qrToQ w.2.2.1 : ℝ) + (qrToQ
        w.2.2.2 : ℝ))
      + (qrToQ cC : ℝ) := by
    have hqr : ∀ q : QR, (qrToQ q : ℝ) = (qrVal q : ℝ) := fun _ => rfl
    unfold oxGenFCfg cornerOxCfg oxGenF cornerVec6
    simp only [vec6, w, hqr, qrVal, dZero, Int.cast_zero, Nat.cast_zero, zero_add, zero_div]
      at hB_eq ⊢
    rw [hB_eq]
    cases gHalf <;> cases hasBump <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  rw [hlin]
  have h1t : 0 ≤ 1 - t := by linarith
  have hge : (1 - t) * evalPoly2D (pLo k) y1 y4 + t * evalPoly2D (pHi k) y1 y4 ≤
      (1 - t) * oxGenFCfg (cornerOxCfg ⟨gHalf, lm1, lm4, cdLo, w.1, w.2.1, w.2.2.1, w.2.2.2, pLo k⟩)
        (cornerVec6 k y1 y4)
      + t * oxGenFCfg (cornerOxCfg ⟨gHalf, lm1, lm4, cdHi, w.1, w.2.1, w.2.2.1, w.2.2.2, pHi k⟩)
        (cornerVec6 k y1 y4) :=
    add_le_add (mul_le_mul_of_nonneg_left (le_of_lt h1) h1t) (mul_le_mul_of_nonneg_left (le_of_lt
      h2) ht0)
  have hqr' : ∀ q : QR, (qrVal q : ℝ) = (qrToQ q : ℝ) := fun _ => rfl
  simp only [hqr'] at hb
  linarith

/-- Universal 1-call closure for ALL 6 pure-`d2` smooth regimes (`Q_L, Q_H, H_LL, H_HL, H_LH_neg,
H_HH_neg`). -/
theorem master_d2_regime_close
    (gHalf lm1 lm4 : Bool) (root : CBox6) (root2 : CBox2)
    (cdLo cdHi : QR) (pLo pHi : Fin 7 → Poly2D)
    (cfgD2Lo cfgD2Hi : OxDebtCfg)
    (hrootB : checkDerivRootB cfgD2Lo root = true)
    (hloW : root.lo 1 = wLoQR ∧ root.lo 2 = wLoQR ∧ root.lo 4 = wLoQR ∧ root.lo 5 = wLoQR)
    (hhiW : root.hi 1 = wHiQR ∧ root.hi 2 = wHiQR ∧ root.hi 4 = wHiQR ∧ root.hi 5 = wHiQR)
    (hgLo : cfgD2Lo.gHalf = gHalf) (hgHi : cfgD2Hi.gHalf = gHalf)
    (hlmLo : cfgD2Lo.lmMask = vec6 lm1 true true lm4 true true)
    (hlmHi : cfgD2Hi.lmMask = vec6 lm1 true true lm4 true true)
    (hBLo : (qrToQ cfgD2Lo.cB : ℝ) ≤ (qrToQ cdLo : ℝ))
    (hBHi : (qrToQ cdHi : ℝ) ≤ (qrToQ cfgD2Hi.cB : ℝ))
    (hr2 : root.lo 0 = root2.lo 0 ∧ root.hi 0 = root2.hi 0 ∧
           (qrToQ (root.lo 3) : ℝ) ≤ (qrToQ (root2.lo 1) : ℝ) ∧
           (qrToQ (root2.hi 1) : ℝ) ≤ (qrToQ (root.hi 3) : ℝ))
    (hd2Lo : ∀ x, (tBox root).mem x → 0 < oxD2WingTarget cfgD2Lo x)
    (hd2Hi : ∀ x, (tBox root).mem x → 0 < oxD2WingTarget cfgD2Hi x)
    (hMlo : ∀ (k : Fin 7) (y1 y4 : ℝ),
      (qrToQ (root2.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2.hi 0) : ℝ) →
      (qrToQ (root2.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2.hi 1) : ℝ) →
      let w := cornerWingsQR k
      evalPoly2D (pLo k) y1 y4 <
        oxGenFCfg (cornerOxCfg ⟨gHalf, lm1, lm4, cdLo, w.1, w.2.1, w.2.2.1, w.2.2.2, pLo k⟩)
          (cornerVec6 k y1 y4))
    (hMhi : ∀ (k : Fin 7) (y1 y4 : ℝ),
      (qrToQ (root2.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrToQ (root2.hi 0) : ℝ) →
      (qrToQ (root2.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrToQ (root2.hi 1) : ℝ) →
      let w := cornerWingsQR k
      evalPoly2D (pHi k) y1 y4 <
        oxGenFCfg (cornerOxCfg ⟨gHalf, lm1, lm4, cdHi, w.1, w.2.1, w.2.2.1, w.2.2.2, pHi k⟩)
          (cornerVec6 k y1 y4))
    -- Per-slice arguments:
    {hasBump : Bool} {cB cA cBb cC a1 b1 a4 b4 : QR}
    (hbern : checkSlice7Corners cdLo cdHi pLo pHi hasBump cB cA cBb cC a1 b1 a4 b4 = true)
    (hsub1 : (qrToQ (root2.lo 0) : ℝ) ≤ (qrToQ a1 : ℝ) ∧ (qrToQ b1 : ℝ) ≤ (qrToQ (root2.hi 0) : ℝ))
    (hsub4 : (qrToQ (root2.lo 1) : ℝ) ≤ (qrToQ a4 : ℝ) ∧ (qrToQ b4 : ℝ) ≤ (qrToQ (root2.hi 1) : ℝ))
    {x : Fin 6 → ℝ}
    (hx0 : (qrToQ a1 : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ b1 : ℝ))
    (hx1 : (qrToQ wLoQR : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ wHiQR : ℝ))
    (hx2 : (qrToQ wLoQR : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ wHiQR : ℝ))
    (hx3 : (qrToQ a4 : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ b4 : ℝ))
    (hx4 : (qrToQ wLoQR : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ wHiQR : ℝ))
    (hx5 : (qrToQ wLoQR : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ wHiQR : ℝ)) :
    0 < oxGenFCfg ⟨gHalf, hasBump, vec6 lm1 true true lm4 true true, cB, cA, cBb, cC⟩ x := by
  set sliceCfg : OxDebtCfg := ⟨gHalf, hasBump, vec6 lm1 true true lm4 true true, cB, cA, cBb, cC⟩
  have hB_bounds := checkSlice7Corners_sound hbern
  have hx_root : (tBox root).mem x := by
    intro i
    match i with
    | 0 => dsimp only [tBox]; rw [hr2.1, hr2.2.1]; exact ⟨le_trans hsub1.1 hx0.1, le_trans hx0.2
      hsub1.2⟩
    | 1 => dsimp only [tBox]; rw [hloW.1, hhiW.1]; exact hx1
    | 2 => dsimp only [tBox]; rw [hloW.2.1, hhiW.2.1]; exact hx2
    | 3 => dsimp only [tBox]; exact ⟨le_trans hr2.2.2.1 (le_trans hsub4.1 hx3.1), le_trans hx3.2
      (le_trans hsub4.2 hr2.2.2.2)⟩
    | 4 => dsimp only [tBox]; rw [hloW.2.2.1, hhiW.2.2.1]; exact hx4
    | 5 => dsimp only [tBox]; rw [hloW.2.2.2, hhiW.2.2.2]; exact hx5
  have hd2_slice : ∀ y, (tBox root).mem y → 0 < oxD2WingTarget sliceCfg y := fun y hy =>
    oxD2WingTarget_pos_of_endpoints hgLo hgHi hlmLo hlmHi
      (le_trans hBLo hB_bounds.1) (le_trans hB_bounds.2.1 hBHi) (hd2Lo y hy) (hd2Hi y hy)
  have hrootB_slice : checkDerivRootB sliceCfg root = true := by
    rw [checkDerivRootB_congr_lmMask hlmLo.symm]; exact hrootB
  have hcorners := oxGenFCfg_corner_pos_of_bern gHalf hasBump lm1 lm4 cdLo cdHi pLo pHi
    cB cA cBb cC a1 b1 a4 b4 hbern (x 0) (x 3) hx0.1 hx0.2 hx3.1 hx3.2
    (fun k => hMlo k (x 0) (x 3) (le_trans hsub1.1 hx0.1) (le_trans hx0.2 hsub1.2)
      (le_trans hsub4.1 hx3.1) (le_trans hx3.2 hsub4.2))
    (fun k => hMhi k (x 0) (x 3) (le_trans hsub1.1 hx0.1) (le_trans hx0.2 hsub1.2)
      (le_trans hsub4.1 hx3.1) (le_trans hx3.2 hsub4.2))
  exact ox_wing_collapse_7corners_pt_d2 sliceCfg root hrootB_slice rfl hloW hhiW hd2_slice hx_root
    hcorners

end Kepler.Nli.OxCompact.Masters
