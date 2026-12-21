/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Local.QuadDirect.QuadGeom
public import LeanPool.Kepler.Text.Local.PentHexDirect.CertSoundDirect56
public import LeanPool.Kepler.Text.Local.QuadDirect.CertSmall
public import LeanPool.Kepler.Text.Local.QuadDirect.Shards.CertIneq4a
public import LeanPool.Kepler.Text.Local.QuadDirect.Shards.CertIneq4b
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.IntervalOmkClose

/-!
# Cert Sound

Kepler.Text.Local.QuadDirect.CertSound — Concrete `std3` and `quad_pro` (cut `3.01`) Inequalities.

Uses:
  1. `IntervalOmkClose.mainEstimate_OMKYNLT_3336871894_proved` (0-leaf Bernstein) + `clean_y4_std3`
     for `taum_nonneg_std3` (`0 ≤ taum` on `[2, 63/25]^6`);
  2. Unified `PentHexDirect` direct `SJet56` engine
  (`CertCore56`/`CertSoundDirect56`/`CertSoundAnalytic56`)
     for `taum_ge_qpro_std_lo` and `taum_ge_qpro_pro_lo` (`y4 ∈ [7071/2500, 301/100]`);
plus 2 pure-kernel negative controls (`neg_ctl_unsplit_root`, `neg_ctl_bad_tag`).
(`CertIneq2`, `CertIneq3`, `CertIneq5` are unified into `PentHexDirect` `Cert1AEar`,
`Cert1BQStd`, and `Cert1BQCut` under `(cDih, r1) = (33/200, -11/100)`.)

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Text.Local.QuadDirect

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ vec6)
open Kepler.Nli.Engines.LpCompact
open Kepler.Text.Local.PentHexDirect


/-! ## 1. Helper: Box Membership & Squared Bounds -/

private theorem tBox_eq_bounds (b : CBox6) (l0 u0 l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 : ℝ)
    (hb : ((qrToQ (b.lo 0) : ℝ) = l0 ∧ (qrToQ (b.hi 0) : ℝ) = u0) ∧
          ((qrToQ (b.lo 1) : ℝ) = l1 ∧ (qrToQ (b.hi 1) : ℝ) = u1) ∧
          ((qrToQ (b.lo 2) : ℝ) = l2 ∧ (qrToQ (b.hi 2) : ℝ) = u2) ∧
          ((qrToQ (b.lo 3) : ℝ) = l3 ∧ (qrToQ (b.hi 3) : ℝ) = u3) ∧
          ((qrToQ (b.lo 4) : ℝ) = l4 ∧ (qrToQ (b.hi 4) : ℝ) = u4) ∧
          ((qrToQ (b.lo 5) : ℝ) = l5 ∧ (qrToQ (b.hi 5) : ℝ) = u5)) :
    ∀ x, (tBox b).mem x ↔
      (l0 ≤ x 0 ∧ x 0 ≤ u0) ∧ (l1 ≤ x 1 ∧ x 1 ≤ u1) ∧ (l2 ≤ x 2 ∧ x 2 ≤ u2) ∧
      (l3 ≤ x 3 ∧ x 3 ≤ u3) ∧ (l4 ≤ x 4 ∧ x 4 ≤ u4) ∧ (l5 ≤ x 5 ∧ x 5 ≤ u5) := fun x =>
  ⟨fun hx => ⟨hb.1.1 ▸ hb.1.2 ▸ hx 0, hb.2.1.1 ▸ hb.2.1.2 ▸ hx 1, hb.2.2.1.1 ▸ hb.2.2.1.2 ▸ hx 2,
     hb.2.2.2.1.1 ▸ hb.2.2.2.1.2 ▸ hx 3, hb.2.2.2.2.1.1 ▸ hb.2.2.2.2.1.2 ▸ hx 4, hb.2.2.2.2.2.1 ▸
       hb.2.2.2.2.2.2 ▸ hx 5⟩,
   fun h i => by fin_cases i <;> [exact hb.1.1 ▸ hb.1.2 ▸ h.1; exact hb.2.1.1 ▸ hb.2.1.2 ▸ h.2.1;
     exact hb.2.2.1.1 ▸ hb.2.2.1.2 ▸ h.2.2.1; exact hb.2.2.2.1.1 ▸ hb.2.2.2.1.2 ▸ h.2.2.2.1;
     exact hb.2.2.2.2.1.1 ▸ hb.2.2.2.2.1.2 ▸ h.2.2.2.2.1; exact hb.2.2.2.2.2.1 ▸ hb.2.2.2.2.2.2 ▸
       h.2.2.2.2.2]⟩

private theorem tBox_mem_quad (b : CBox6) (l4 u4 l5 u5 l6 u6 : ℝ)
    (hb : ((qrToQ (b.lo 0) : ℝ) = 2 ∧ (qrToQ (b.hi 0) : ℝ) = 63 / 25) ∧
          ((qrToQ (b.lo 1) : ℝ) = 2 ∧ (qrToQ (b.hi 1) : ℝ) = 63 / 25) ∧
          ((qrToQ (b.lo 2) : ℝ) = 2 ∧ (qrToQ (b.hi 2) : ℝ) = 63 / 25) ∧
          ((qrToQ (b.lo 3) : ℝ) = l4 ∧ (qrToQ (b.hi 3) : ℝ) = u4) ∧
          ((qrToQ (b.lo 4) : ℝ) = l5 ∧ (qrToQ (b.hi 4) : ℝ) = u5) ∧
          ((qrToQ (b.lo 5) : ℝ) = l6 ∧ (qrToQ (b.hi 5) : ℝ) = u6))
    {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧
      y3 ≤ 63 / 25)
    (h4 : l4 ≤ y4 ∧ y4 ≤ u4) (h5 : l5 ≤ y5 ∧ y5 ≤ u5) (h6 : l6 ≤ y6 ∧ y6 ≤ u6) :
    (tBox b).mem (vec6 y1 y2 y3 y4 y5 y6) :=
  (tBox_eq_bounds b 2 (63 / 25) 2 (63 / 25) 2 (63 / 25) l4 u4 l5 u5 l6 u6 hb _).mpr ⟨h1, h2, h3, h4,
    h5, h6⟩

private theorem qr_val_2 : (qrToQ ⟨2, 0⟩ : ℝ) = 2 := by norm_num [qrToQ,
  Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private theorem qr_val_301 : (qrToQ ⟨301, 99⟩ : ℝ) = 301 / 100 := by norm_num [qrToQ,
  Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private theorem qr_val_63_24 : (qrToQ ⟨63, 24⟩ : ℝ) = 63 / 25 := by norm_num [qrToQ,
  Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private theorem qr_val_61_19 : (qrToQ ⟨61, 19⟩ : ℝ) = 61 / 20 := by norm_num [qrToQ,
  Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private theorem qr_val_7071 : (qrToQ ⟨7071, 2499⟩ : ℝ) = 7071 / 2500 := by norm_num [qrToQ,
  Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private theorem qr_val_5657 : (qrToQ ⟨5657, 1999⟩ : ℝ) = 5657 / 2000 := by norm_num [qrToQ,
  Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]

/-! ## 2. 64-Corner Preconditions (Unified `PentHexDirect.CertSoundAnalytic56`) -/

private theorem deltaY_gt_box (c l4 h4 l6 h6 : ℤ)
    (hl4 : 0 ≤ l4 := by norm_num) (hl6 : 0 ≤ l6 := by norm_num)
    (hchk : allCorners6_5 (fun a1 a2 a3 a4 a5 a6 => decide (c * 10000 * 10000 * 10000 < deltaXZ5 a1
      a2 a3 a4 a5 a6))
      40000 63504 40000 63504 40000 63504 l4 h4 40000 63504 l6 h6 = true := by decide +kernel)
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : (l4 : ℝ) / 10000 ≤ y4 * y4 ∧ y4 * y4 ≤ (h4 : ℝ) / 10000)
    (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25)
    (hy6 : (l6 : ℝ) / 10000 ≤ y6 * y6 ∧ y6 * y6 ≤ (h6 : ℝ) / 10000) :
    (c : ℝ) < deltaY y1 y2 y3 y4 y5 y6 :=
  deltaX_gt_of_allCorners5 10000 c 40000 63504 40000 63504 40000 63504 l4 h4 40000 63504 l6 h6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl4 (by norm_num) hl6 hchk
    (x1 := y1 * y1) (x2 := y2 * y2) (x3 := y3 * y3) (x4 := y4 * y4) (x5 := y5 * y5) (x6 := y6 * y6)
    ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
    hy4 ⟨by nlinarith, by nlinarith⟩ hy6

private theorem deltaY_gt_std3 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    (127 : ℝ) < deltaY y1 y2 y3 y4 y5 y6 :=
  deltaY_gt_box 127 40000 63504 40000 63504 (hy1 := hy1) (hy2 := hy2) (hy3 := hy3)
    (hy4 := ⟨by nlinarith, by nlinarith⟩) (hy5 := hy5) (hy6 := ⟨by nlinarith, by nlinarith⟩)

private theorem deltaY_gt_lo_box {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 63 / 25 ≤ y4 ∧ y4 ≤ 61 / 20) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 2 ≤ y6 ∧ y6 ≤ 5657 /
      2000) :
    (20 : ℝ) < deltaY y1 y2 y3 y4 y5 y6 :=
  deltaY_gt_box 20 63504 93025 40000 80005 (hy1 := hy1) (hy2 := hy2) (hy3 := hy3)
    (hy4 := ⟨by nlinarith, by nlinarith⟩) (hy5 := hy5) (hy6 := ⟨by nlinarith, by nlinarith⟩)

private theorem quad_box_pre {box : CBox6}
    (hmem : ∀ x, (tBox box).mem x → (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧
      (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧ (7071 / 2500 ≤ x 3 ∧ x 3 ≤ 301 / 100) ∧
      (2 ≤ x 4 ∧ x 4 ≤ 2) ∧ (2 ≤ x 5 ∧ x 5 ≤ 63 / 25)) :
    (∀ x, (tBox box).mem x → ∀ i : Fin 6, 0 < x i) ∧
    (∀ x, (tBox box).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) ∧
    (∀ x, (tBox box).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)) ∧
    (∀ x, (tBox box).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)) ∧
    (∀ x, (tBox box).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
  refine ⟨fun x hx i => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hmem x hx
    fin_cases i
    · exact lt_of_lt_of_le (by norm_num) h0.1
    · exact lt_of_lt_of_le (by norm_num) h1.1
    · exact lt_of_lt_of_le (by norm_num) h2.1
    · exact lt_of_lt_of_le (by norm_num) h3.1
    · exact lt_of_lt_of_le (by norm_num) h4.1
    · exact lt_of_lt_of_le (by norm_num) h5.1
  · obtain ⟨h0, h1, _, _, _, h5⟩ := hmem x hx; exact upsX_pos_of_pent_face h0 h1 ⟨h5.1, by linarith
    [h5.2]⟩
  · obtain ⟨_, h1, h2, h3, _, _⟩ := hmem x hx; exact upsX_pos_of_pent_face h1 h2 ⟨by linarith
    [h3.1], by linarith [h3.2]⟩
  · obtain ⟨h0, _, h2, _, h4, _⟩ := hmem x hx; exact upsX_pos_of_pent_face h0 h2 ⟨h4.1, by linarith
    [h4.2]⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hmem x hx
    exact twoEulerAY_pos_of_pent_ear h0 h1 h2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
      ⟨by linarith [h4.1], by linarith [h4.2]⟩ ⟨by linarith [h5.1], by linarith [h5.2]⟩

/-! ## 3. The Three Certified Real-Variable Inequalities -/

private theorem quad_euler_ge (c0 : OxI.QR) (cy : Fin 6 → OxI.QR) (c0Eff s1 s2 s3 : SI)
    (hcy0 : cy 0 = mkQ 0 1) (hcy4 : cy 4 = mkQ 0 1) (hcy5 : cy 5 = mkQ 0 1)
    (hc0 : V2Sound.siMem c0Eff ((qrToQ c0 : ℝ) - sol0))
    (hs1 : V2Sound.siMem s1 (qrToQ (cy 1) : ℝ))
    (hs2 : V2Sound.siMem s2 (qrToQ (cy 2) : ℝ))
    (hs3 : V2Sound.siMem s3 (qrToQ (cy 3) : ℝ))
    (box : CBox6) (sym : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hmem : ∀ x, (tBox box).mem x → (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧
      (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧ (7071 / 2500 ≤ x 3 ∧ x 3 ≤ 301 / 100) ∧
      (2 ≤ x 4 ∧ x 4 ≤ 2) ∧ (2 ≤ x 5 ∧ x 5 ≤ 63 / 25))
    (hchk : checkPhTreeDirect [evalPhEulerDirect56 c0Eff .zero s1 s2 s3 .zero .zero] sym box tree =
      true)
    (v : Fin 6 → ℝ) (hv : (tBox box).mem v) (hsym : ∀ p ∈ sym, v p.1 ≤ v p.2) :
    0 < taum (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) +
        (qrToQ c0 : ℝ) + (qrToQ (cy 1) : ℝ) * v 1 + (qrToQ (cy 2) : ℝ) * v 2 + (qrToQ (cy 3) : ℝ) *
          v 3 := by
  have hpre := quad_box_pre hmem
  have hz : V2Sound.siMem .zero (qrToQ (mkQ 0 1) : ℝ) := by
    have : (qrToQ (mkQ 0 1) : ℝ) = 0 := by norm_num [mkQ, qrToQ,
      Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    rw [this]; exact V2Sound.siMem_zero
  have hsp := eulerDirect_spec_ph c0 cy c0Eff .zero s1 s2 s3 .zero .zero
    hc0 (hcy0 ▸ hz) hs1 hs2 hs3 (hcy4 ▸ hz) (hcy5 ▸ hz) box hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1
      hpre.2.2.2.2
  have hres := checkPhTreeDirect_single_sound hsp sym tree hchk v hv hsym
  have h0q : (qrToQ (mkQ 0 1) : ℝ) = 0 := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  simp only [Kepler.Text.Local.PentHexDirect.eulerTaumTarget, Fin.sum_univ_six, hcy0, hcy4, hcy5,
    h0q, zero_mul, add_zero] at hres
  linarith

/-- **Ineq 1 (`std3`)**: `0 ≤ taum y1 y2 y3 y4 y5 y6` on `[2, 63/25]^6`.
Pins `y4, y5, y6` to `2` via `clean_y4_std3` and closes the `[2, 63/25]^3 × {2}^3` face via
the 0-leaf Bernstein theorem `IntervalOmkClose.mainEstimate_OMKYNLT_3336871894_proved`. -/
theorem taum_nonneg_std3 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 ≤ taum y1 y2 y3 y4 y5 y6 := by
  have hbox := tBox_eq_bounds box_clean_y4_std3 2 (63 / 25) 2 (63 / 25) 2 (63 / 25) 2 (63 / 25) 2
    (63 / 25) 2 (63 / 25)
    (by simp [box_clean_y4_std3, vec6, qr_val_2, qr_val_63_24])
  have hpin4 : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (2 ≤ a4 ∧ a4 ≤ 63 / 25) → (2 ≤ a5 ∧ a5 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) →
      taum a1 a2 a3 2 a5 a6 ≤ taum a1 a2 a3 a4 a5 a6 := fun a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 =>
    taum_mono_y4_5 a1 a2 a3 2 a4 a5 a6 (by linarith) (by linarith) (by linarith) (by norm_num) h4.1
      (fun t ht => lt_trans (by norm_num) (deltaY_gt_std3 h1 h2 h3 ⟨ht.1, le_trans ht.2 h4.2⟩ h5
        h6))
      (fun t ht => upsX_pos_of_pent_face h2 h3 ⟨ht.1, by linarith [ht.2, h4.2]⟩)
      fun t ht => by
        have h := cleanDerivDirect_pos_ph 0 box_clean_y4_std3 [] tree_clean_y4_std3
          cert_clean_y4_std3
          (vec6 a1 a2 a3 t a5 a6) ((hbox _).mpr ⟨h1, h2, h3, ⟨ht.1, le_trans ht.2 h4.2⟩, h5, h6⟩)
            (by simp)
        simpa [cleanDerivTarget, vec6] using h
  have h4 := hpin4 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have h5 : taum y1 y2 y3 2 2 y6 ≤ taum y1 y2 y3 2 y5 y6 := by
    rw [← taum_cyc_5 y1 y2 y3 2 2 y6, ← taum_cyc_5 y1 y2 y3 2 y5 y6]
    exact hpin4 y2 y3 y1 y5 y6 2 hy2 hy3 hy1 hy5 hy6 ⟨le_rfl, by norm_num⟩
  have h6 : taum y1 y2 y3 2 2 2 ≤ taum y1 y2 y3 2 2 y6 := by
    rw [← taum_cyc_5 y1 y2 y3 2 2 2, ← taum_cyc_5 y2 y3 y1 2 2 2, ← taum_cyc_5 y1 y2 y3 2 2 y6, ←
      taum_cyc_5 y2 y3 y1 2 y6 2]
    exact hpin4 y3 y1 y2 y6 2 2 hy3 hy1 hy2 hy6 ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩
  have hbase : taum y1 y2 y3 2 2 2 ≥ (0.0 : ℝ) :=
    Kepler.Nli.Tier1Diet.IntervalOmkClose.mainEstimate_OMKYNLT_3336871894_proved
      y1 y2 y3 2 2 2
      (by norm_num; linarith [hy1.1]) (by norm_num; linarith [hy1.2])
      (by norm_num; linarith [hy2.1]) (by norm_num; linarith [hy2.2])
      (by norm_num; linarith [hy3.1]) (by norm_num; linarith [hy3.2])
      le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
  norm_num at hbase
  linarith

private theorem taum_pin_y5_lo {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 63 / 25 ≤ y4 ∧ y4 ≤ 61 / 20) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 2 ≤ y6 ∧ y6 ≤ 5657 /
      2000) :
    taum y1 y2 y3 y4 2 y6 ≤ taum y1 y2 y3 y4 y5 y6 :=
  taum_mono_y5_5 y1 y2 y3 y4 2 y5 y6 (by linarith) (by linarith) (by linarith) (by norm_num) hy5.1
    (fun t ht => lt_trans (by norm_num) (deltaY_gt_lo_box hy1 hy2 hy3 hy4 ⟨ht.1, le_trans ht.2
      hy5.2⟩ hy6))
    (fun t ht => upsX_pos_of_pent_face hy3 hy1 ⟨ht.1, by linarith [ht.2, hy5.2]⟩)
    fun t ht => by
      have h := cleanDerivDirect_pos_ph 1 box_clean_y5_lo [] tree_clean_y5_lo cert_clean_y5_lo
        (vec6 y1 y2 y3 y4 t y6)
        (tBox_mem_quad box_clean_y5_lo (63 / 25) (61 / 20) 2 (63 / 25) 2 (5657 / 2000)
          (by simp [box_clean_y5_lo, vec6, qr_val_2, qr_val_63_24, qr_val_61_19, qr_val_5657])
          hy1 hy2 hy3 hy4 ⟨ht.1, le_trans ht.2 hy5.2⟩ hy6)
        (by simp)
      simpa [cleanDerivTarget, vec6] using h

private theorem taum_pin_y6_lo {y1 y2 y3 y4 p y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 63 / 25 ≤ y4 ∧ y4 ≤ 61 / 20) (hp : 2 ≤ p) (hpy6 : p ≤ y6) (hy6 : y6 ≤ 5657 / 2000) :
    taum y1 y2 y3 y4 2 p ≤ taum y1 y2 y3 y4 2 y6 :=
  taum_mono_y6_5 y1 y2 y3 y4 2 p y6 (by linarith) (by linarith) (by linarith) (by linarith) hpy6
    (fun t ht => lt_trans (by norm_num) (deltaY_gt_lo_box hy1 hy2 hy3 hy4 ⟨le_rfl, by norm_num⟩
      ⟨le_trans hp ht.1, le_trans ht.2 hy6⟩))
    (fun t ht => upsX_pos_of_pent_face hy1 hy2 ⟨le_trans hp ht.1, by linarith [ht.2, hy6]⟩)
    fun t ht => by
      have h := cleanDerivDirect_pos_ph 2 box_clean_y6_lo [] tree_clean_y6_lo cert_clean_y6_lo
        (vec6 y1 y2 y3 y4 2 t)
        (tBox_mem_quad box_clean_y6_lo (63 / 25) (61 / 20) 2 2 2 (5657 / 2000)
          (by simp [box_clean_y6_lo, vec6, qr_val_2, qr_val_63_24, qr_val_61_19, qr_val_5657])
          hy1 hy2 hy3 hy4 ⟨le_rfl, le_rfl⟩ ⟨le_trans hp ht.1, le_trans ht.2 hy6⟩)
        (by simp)
      simpa [cleanDerivTarget, vec6] using h

theorem taum_ge_qpro_std_lo {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 7071 / 2500 ≤ y4 ∧ y4 ≤ 301 / 100) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 2 ≤ y6 ∧ y6 ≤ 63
      / 25) :
    (0 : ℝ) ≤ taum y1 y2 y3 y4 y5 y6 - 159408 / 1000000 - (3 / 40) * (y2 + y3) + (3 / 25) * y4 := by
  have h5 := taum_pin_y5_lo hy1 hy2 hy3 ⟨by linarith [hy4.1], le_trans hy4.2 (by norm_num)⟩ hy5
    ⟨hy6.1, by linarith [hy6.2]⟩
  have h6 := taum_pin_y6_lo hy1 hy2 hy3 ⟨by linarith [hy4.1], le_trans hy4.2 (by norm_num)⟩ le_rfl
    hy6.1 (by linarith [hy6.2])
  suffices hbase : ∀ a2 a3 : ℝ, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → a2 ≤ a3 →
      (0 : ℝ) ≤ taum y1 a2 a3 y4 2 2 - 159408 / 1000000 - (3 / 40) * (a2 + a3) + (3 / 25) * y4 by
    rcases le_total y2 y3 with h23 | h32
    · linarith [hbase y2 y3 hy2 hy3 h23]
    · rw [← taum_swap23_5 y1 y2 y3 y4 2 2] at h6; linarith [hbase y3 y2 hy3 hy2 h32]
  intro a2 a3 ha2 ha3 h23
  have hbox := tBox_eq_bounds box_ineq4a_qpro_std 2 (63 / 25) 2 (63 / 25) 2 (63 / 25) (7071 / 2500)
    (301 / 100) 2 2 2 2
    (by simp [box_ineq4a_qpro_std, vec6, qr_val_2, qr_val_63_24, qr_val_301, qr_val_7071])
  have hres := quad_euler_ge (mkQ (-159408) 1000000)
    (vec6 (mkQ 0 1) (mkQ (-3) 40) (mkQ (-3) 40) (mkQ 3 25) (mkQ 0 1) (mkQ 0 1))
    c0EffPhQProStd (siPackQR56 (mkQ (-3) 40)) (siPackQR56 (mkQ (-3) 40)) (siPackQR56 (mkQ 3 25))
    rfl rfl rfl (V2Sound.siMem_sub (V2Sound.siMem_packQR56 _) ph_siMem_sol0)
    (V2Sound.siMem_packQR56 _) (V2Sound.siMem_packQR56 _) (V2Sound.siMem_packQR56 _)
    box_ineq4a_qpro_std [(1, 2)] tree_ineq4a_qpro_std
    (fun x hx => by obtain ⟨h0, h1, h2, h3, h4, h5⟩ := (hbox x).mp hx; exact ⟨h0, h1, h2, h3, h4,
      ⟨h5.1, by linarith [h5.2]⟩⟩)
    cert_ineq4a_qpro_std (vec6 y1 a2 a3 y4 2 2)
    ((hbox _).mpr ⟨hy1, ha2, ha3, hy4, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩)
    (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h23)
  simp only [vec6, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres; norm_num at hres;
    linarith

theorem taum_ge_qpro_pro_lo {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 7071 / 2500 ≤ y4 ∧ y4 ≤ 301 / 100) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 63 / 25 ≤ y6 ∧ y6
      ≤ 5657 / 2000) :
    (0 : ℝ) ≤ taum y1 y2 y3 y4 y5 y6 - 317592 / 1000000 + (3 / 40) * (y2 + y3) - (3 / 25) * y4 := by
  have h5 := taum_pin_y5_lo hy1 hy2 hy3 ⟨by linarith [hy4.1], le_trans hy4.2 (by norm_num)⟩ hy5 ⟨by
    linarith [hy6.1], hy6.2⟩
  have h6 := taum_pin_y6_lo hy1 hy2 hy3 ⟨by linarith [hy4.1], le_trans hy4.2 (by norm_num)⟩ (by
    norm_num) hy6.1 hy6.2
  have hbox := tBox_eq_bounds box_ineq4b_qpro_pro 2 (63 / 25) 2 (63 / 25) 2 (63 / 25) (7071 / 2500)
    (301 / 100) 2 2 (63 / 25) (63 / 25)
    (by simp [box_ineq4b_qpro_pro, vec6, qr_val_2, qr_val_63_24, qr_val_301, qr_val_7071])
  have hres := quad_euler_ge (mkQ (-317592) 1000000)
    (vec6 (mkQ 0 1) (mkQ 3 40) (mkQ 3 40) (mkQ (-3) 25) (mkQ 0 1) (mkQ 0 1))
    c0EffPhQProPro (siPackQR56 (mkQ 3 40)) (siPackQR56 (mkQ 3 40)) (siPackQR56 (mkQ (-3) 25))
    rfl rfl rfl (V2Sound.siMem_sub (V2Sound.siMem_packQR56 _) ph_siMem_sol0)
    (V2Sound.siMem_packQR56 _) (V2Sound.siMem_packQR56 _) (V2Sound.siMem_packQR56 _)
    box_ineq4b_qpro_pro [] tree_ineq4b_qpro_pro
    (fun x hx => by obtain ⟨h0, h1, h2, h3, h4, h5⟩ := (hbox x).mp hx; exact ⟨h0, h1, h2, h3, h4,
      ⟨by linarith [h5.1], h5.2⟩⟩)
    cert_ineq4b_qpro_pro (vec6 y1 y2 y3 y4 2 (63 / 25))
    ((hbox _).mpr ⟨hy1, hy2, hy3, hy4, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩)
    (by simp)
  simp only [vec6, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres; norm_num at hres;
    linarith

/-! ## 4. Pure-Kernel Negative Controls (`= false := by decide +kernel`) -/

/-- Negative control 1: unsplit root `k2t` on `box_ineq4a_qpro_std` MUST be rejected (`false`). -/
theorem neg_ctl_unsplit_root :
    checkPhTreeDirect [evPhQProStd] [(1, 2)] box_ineq4a_qpro_std (.k2t 0 []) = false := by
  decide +kernel

/-- Negative control 2: invalid dihedral shift tag (`t0 = 1`) on `box_ineq4a_qpro_std` MUST be
rejected (`false`). -/
theorem neg_ctl_bad_tag :
    checkPhTreeDirect [evPhQProStd] [(1, 2)] box_ineq4a_qpro_std (.k2t 1 []) = false := by
  decide +kernel

end Kepler.Text.Local.QuadDirect
