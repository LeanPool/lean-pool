/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Local.PentHexDirect.Analytic1A
public import LeanPool.Kepler.Text.Local.PentHexDirect.FastJet3Sound
public import LeanPool.Kepler.Text.Local.PentHexDirect.SynqiwnAlg
public import LeanPool.Kepler.Text.Local.PentHexDirect.PtolemyVpw
public import LeanPool.Kepler.Text.Local.PentHexDirect.PentGeom
public import LeanPool.Kepler.Text.Local.PentHexDirect.Shards.Cert5E1A
public import LeanPool.Kepler.Text.Local.PentHexDirect.Shards.Cert5E1B
public import LeanPool.Kepler.Text.Local.PentHexDirect.Shards.Cert5E2A
public import LeanPool.Kepler.Text.Local.PentHexDirect.Shards.Cert5E2B
public import LeanPool.Kepler.Text.Local.PentHexDirect.Shards.Cert5MidA1B1
public import LeanPool.Kepler.Text.Local.PentHexDirect.Shards.Cert5MidA2B1
public import LeanPool.Kepler.Text.Local.PentHexDirect.Shards.Cert5MidB2

/-!
# Analytic5T1

Kepler.Text.Local.PentHexDirect.Analytic5T1

  Complete `5T1` Analytic Bridge (`0.616 ≤ tau5 v` for all `5T1` configurations:
  all 5 edges = 2, all 5 diagonals ≥ 3.01, `v ∈ Poly5 (301/100)`):
  1. Shared ear-sign shift lemma + secant `deltaY > 0` curve lemmas.
  2. `ph_5T1_az_ge` & `ph_5T1_mid_dih_le`, yielding WLOG `0.322 ≤ dih2(Ear 1)` ⇒ `20 ≤ deltaY(Ear
  1)`.
  3. `ph_5T1_ear1_ge` & `ph_5T1_ear2_ge`.
  4. `ph_5T1_mid_ge` (4 cases `A1B1..A2B2`).
  5. `poly5G_5T1_ge_0616`.

  Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `LocalAuto2..38`
  imports.
-/

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open Kepler.Geom (V3)
open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ deltaXY vec6)
open Kepler.Nli.Engines.LpCompact


/-! ## 1. Universal Ear Shift-Sign & Secant `deltaY > 0` Helpers -/

lemma ear_deltaX4_0_neg {y0 y1 y2 d : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd : 301 / 100 ≤ d) :
    deltaX4 (y0 * y0) (y1 * y1) (y2 * y2) (d * d) 4 4 < 0 := by
  unfold deltaX4
  have hp : 0 ≤ (y1 * y1 - 4) * (y2 * y2 - 4) := mul_nonneg (by nlinarith) (by nlinarith)
  have hl : -(y0 * y0) + y1 * y1 + y2 * y2 - 2 * (d * d) + 8 ≤ -(14 / 10 : ℝ) := by nlinarith
  nlinarith

lemma ear_deltaX4_1_pos {y0 y1 y2 d : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd : 301 / 100 ≤ d) :
    0 < deltaX4 (y1 * y1) (y2 * y2) (y0 * y0) 4 4 (d * d) := by
  unfold deltaX4
  have h1' : 4 ≤ y1 * y1 := by nlinarith
  have h2' : 4 ≤ y2 * y2 ∧ y2 * y2 ≤ (63 / 25) ^ 2 := ⟨by nlinarith, by nlinarith⟩
  have hlin : (y1 * y1 + y0 * y0 - 4) * (301 / 100 : ℝ) ^ 2 ≤ (y1 * y1 + y0 * y0 - 4) * (d * d) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by nlinarith)
  have h1'' : 6 ≤ y2 * y2 + y0 * y0 + 50601 / 10000 - y1 * y1 := by nlinarith
  have h2'' : 27 / 10 ≤ (301 / 100 : ℝ) ^ 2 - y2 * y2 := by nlinarith
  nlinarith

lemma ear_deltaX4_2_pos {y0 y1 y2 d : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd : 301 / 100 ≤ d) :
    0 < deltaX4 (y2 * y2) (y0 * y0) (y1 * y1) 4 (d * d) 4 := by
  rw [show deltaX4 (y2 * y2) (y0 * y0) (y1 * y1) 4 (d * d) 4 =
    deltaX4 (y2 * y2) (y1 * y1) (y0 * y0) 4 4 (d * d) by unfold deltaX4; ring]
  exact ear_deltaX4_1_pos h0 h2 h1 hd

private lemma ear_deltaY_pos_of_y0_endpoints {y0 y0_hi y1 y2 d : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ y0_hi) (hd : 0 < d)
    (hD2 : 0 < deltaY 2 y1 y2 d 2 2) (hDhi : 0 < deltaY y0_hi y1 y2 d 2 2) :
    0 < deltaY y0 y1 y2 d 2 2 := by
  rcases eq_or_lt_of_le (le_trans h0.1 h0.2) with h2eq | h2lt
  · rw [show y0 = 2 by linarith]; exact hD2
  · have hat : (4 : ℝ) ≤ y0 * y0 := by nlinarith
    have htb : y0 * y0 ≤ y0_hi * y0_hi := by nlinarith
    have hab : (4 : ℝ) < y0_hi * y0_hi := by nlinarith
    have hid : (y0_hi * y0_hi - 4) * deltaY y0 y1 y2 d 2 2 - ((y0_hi * y0_hi - y0 * y0) * deltaY 2
      y1 y2 d 2 2 + (y0 * y0 - 4) * deltaY y0_hi y1 y2 d 2 2) =
        (d * d) * (y0_hi * y0_hi - 4) * (y0 * y0 - 4) * (y0_hi * y0_hi - y0 * y0) := by
      unfold deltaY deltaX
      ring
    have hnn : 0 ≤ (d * d) * (y0_hi * y0_hi - 4) * (y0 * y0 - 4) * (y0_hi * y0_hi - y0 * y0) := by
      positivity
    have hsum : 0 < (y0_hi * y0_hi - y0 * y0) * deltaY 2 y1 y2 d 2 2 + (y0 * y0 - 4) * deltaY y0_hi
      y1 y2 d 2 2 := by
      rcases eq_or_lt_of_le hat with h1 | h1 <;> [rw [← h1]; skip] <;> nlinarith
    nlinarith

private lemma ear_secant_step {y0_hi y1 y2 d f0 b : ℝ}
    (_hy0_pos : 0 < y0_hi) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (_hf0 : 0 ≤ f0) (_hb : 0 ≤ b)
    (hsec : ∀ y : ℝ, 2 ≤ y ∧ y ≤ 63 / 25 → (f0 + b * (y - 2)) ^ 2 ≤ upsX (y0_hi * y0_hi) (y * y) 4)
    (hgap : -(deltaX4 (y0_hi * y0_hi) (y1 * y1) (y2 * y2) (d * d) 4 4) < (f0 + b * (y1 - 2)) * (f0 +
      b * (y2 - 2)))
    (hd4_neg : deltaX4 (y0_hi * y0_hi) (y1 * y1) (y2 * y2) (d * d) 4 4 < 0) :
    0 < deltaY y0_hi y1 y2 d 2 2 := by
  have hprod : ((f0 + b * (y1 - 2)) * (f0 + b * (y2 - 2))) ^ 2 ≤ upsX (y0_hi * y0_hi) (y1 * y1) 4 *
    upsX (y0_hi * y0_hi) (y2 * y2) 4 := by
    have hu1 := hsec y1 h1; have hu2 := hsec y2 h2
    nlinarith only [mul_le_mul hu1 hu2 (sq_nonneg _) (le_trans (sq_nonneg _) hu1)]
  have hid : 4 * (y0_hi * y0_hi) * deltaY y0_hi y1 y2 d 2 2 =
      upsX (y0_hi * y0_hi) (y1 * y1) 4 * upsX (y0_hi * y0_hi) (y2 * y2) 4 - deltaX4 (y0_hi * y0_hi)
        (y1 * y1) (y2 * y2) (d * d) 4 4 ^ 2 := by
    unfold deltaY deltaX upsX deltaX4; ring
  have hsq_lt : deltaX4 (y0_hi * y0_hi) (y1 * y1) (y2 * y2) (d * d) 4 4 ^ 2 < ((f0 + b * (y1 - 2)) *
    (f0 + b * (y2 - 2))) ^ 2 := by
    rw [← neg_sq]; exact pow_lt_pow_left₀ hgap (by linarith only [hd4_neg]) (by norm_num)
  nlinarith only [hid, hprod, hsq_lt, show (0 : ℝ) < 4 * (y0_hi * y0_hi) by positivity]

private lemma sub2_pow_bounds {y : ℝ} (hy : 2 ≤ y ∧ y ≤ 63 / 25) :
    0 ≤ y - 2 ∧ y - 2 ≤ 13 / 25 ∧ (y - 2) ^ 2 ≤ (13 / 25) ^ 2 ∧
    (y - 2) ^ 3 ≤ (13 / 25) ^ 2 * (y - 2) ∧ (y - 2) ^ 4 ≤ (13 / 25) ^ 2 * (y - 2) ^ 2 := by
  have h1 : 0 ≤ y - 2 := by linarith
  have h2 : y - 2 ≤ 13 / 25 := by linarith
  have hq : 0 ≤ (y - 2) * (13 / 25 - (y - 2)) := by nlinarith only [h1, h2]
  exact ⟨h1, h2, by nlinarith only [h1, h2, hq], by nlinarith only [h1, h2, hq], by nlinarith only
    [h1, h2, hq]⟩

private lemma ear_deltaY_anti_le {y0 y1 y2 d1 d2 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd1 : 301 / 100 ≤ d1) (h12 : d1 ≤ d2) :
    deltaY y0 y1 y2 d2 2 2 ≤ deltaY y0 y1 y2 d1 2 2 :=
  (eq_or_lt_of_le h12).elim (fun h => h ▸ le_rfl) (fun hlt => (ear56_deltaY_strictAnti h0 h1 h2 hd1
    hlt).le)

theorem ear_deltaY_pos_at_y0_eq_2 {y1 y2 d : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd1 : 301 / 100 ≤ d) (hd2 : d ≤ 173 / 100 + (21 / 50) * (y1 + y2)) :
    0 < deltaY 2 y1 y2 d 2 2 := by
  have hmono := ear_deltaY_anti_le ⟨le_rfl, by norm_num⟩ h1 h2 hd1 hd2
  set e := (173 / 100 : ℝ) + (21 / 50) * (y1 + y2)
  have hDe := ear_secant_step (d := e) (f0 := 692 / 100) (b := 173 / 100) (by norm_num) h1 h2 (by
    norm_num) (by norm_num)
    (fun y hy => by unfold upsX; obtain ⟨s1, s2, s3, s4, s5⟩ := sub2_pow_bounds hy; rw [show y = (y
      - 2) + 2 by ring]; nlinarith only [s1, s2, s3, s4, s5])
    (by unfold deltaX4; dsimp only [e]; have hq1 : 0 ≤ (y1 - 2) * (63 / 25 - y1) := by nlinarith
      only [h1.1, h1.2]
        have hq2 : 0 ≤ (y2 - 2) * (63 / 25 - y2) := by nlinarith only [h2.1, h2.2]
        nlinarith only [hq1, hq2, sq_nonneg (y1 - y2)])
    (ear_deltaX4_0_neg ⟨le_rfl, by norm_num⟩ h1 h2 (by linarith))
  linarith

theorem ear_deltaY_pos_of_secant {y0 y0_hi y1 y2 d f0 b : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ y0_hi ∧ y0_hi ≤ 63 / 25)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd : 301 / 100 ≤ d) (hd_hi : d ≤ 173 / 100 + (21 / 50) * (y1 + y2))
    (hf0 : 0 ≤ f0) (hb : 0 ≤ b)
    (hsec : ∀ y : ℝ, 2 ≤ y ∧ y ≤ 63 / 25 → (f0 + b * (y - 2)) ^ 2 ≤ upsX (y0_hi * y0_hi) (y * y) 4)
    (hgap : -(deltaX4 (y0_hi * y0_hi) (y1 * y1) (y2 * y2) (d * d) 4 4) <
      (f0 + b * (y1 - 2)) * (f0 + b * (y2 - 2))) :
    0 < deltaY y0 y1 y2 d 2 2 :=
  ear_deltaY_pos_of_y0_endpoints ⟨h0.1, h0.2.1⟩ (by linarith)
    (ear_deltaY_pos_at_y0_eq_2 h1 h2 hd hd_hi)
    (ear_secant_step (by linarith) h1 h2 hf0 hb hsec hgap
      (ear_deltaX4_0_neg ⟨le_trans h0.1 h0.2.1, h0.2.2⟩ h1 h2 hd))

lemma upsX_secant_252 {y : ℝ} (hy : 2 ≤ y ∧ y ≤ 63 / 25) :
    ((782 / 100 : ℝ) + (273 / 100 : ℝ) * (y - 2)) ^ 2 ≤ upsX ((63 / 25) * (63 / 25)) (y * y) 4 := by
  unfold upsX; obtain ⟨s1, s2, s3, s4, s5⟩ := sub2_pow_bounds hy
  rw [show y = (y - 2) + 2 by ring]; nlinarith only [s1, s2, s3, s4, s5]

theorem ear_deltaY_pos_of_le_308 {y0 y1 y2 d : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd1 : 301 / 100 ≤ d) (hd2 : d ≤ 308 / 100 + (1 / 2 : ℝ) * (y1 + y2 - 4)) :
    0 < deltaY y0 y1 y2 d 2 2 := by
  have hd_hi_ge : 301 / 100 ≤ 308 / 100 + (1 / 2 : ℝ) * (y1 + y2 - 4) := by linarith
  have hmono := ear_deltaY_anti_le h0 h1 h2 hd1 hd2
  have hpos : 0 < deltaY y0 y1 y2 (308 / 100 + (1 / 2 : ℝ) * (y1 + y2 - 4)) 2 2 := by
    refine ear_deltaY_pos_of_secant ⟨h0.1, h0.2, le_rfl⟩ h1 h2 hd_hi_ge (by linarith) (by norm_num)
      (by norm_num)
      (fun _ hy => upsX_secant_252 hy) ?_
    unfold deltaX4; set u : ℝ := y1 - 2; set v : ℝ := y2 - 2
    have hu : 0 ≤ u ∧ u ≤ 13 / 25 := ⟨by linarith, by linarith⟩
    have hv : 0 ≤ v ∧ v ≤ 13 / 25 := ⟨by linarith, by linarith⟩
    rw [show y1 = u + 2 by linarith, show y2 = v + 2 by linarith]
    have hq1 : 0 ≤ u * (13 / 25 - u) := by nlinarith only [hu.1, hu.2]
    have hq2 : 0 ≤ v * (13 / 25 - v) := by nlinarith only [hv.1, hv.2]
    have hq3 : 0 ≤ u * v := by nlinarith only [hu.1, hv.1]
    have hq4 : 0 ≤ (13 / 25 - u) * (13 / 25 - v) := by nlinarith only [hu.2, hv.2]
    nlinarith only [hu.1, hu.2, hv.1, hv.2, hq1, hq2, hq3, hq4, sq_nonneg (u + v - 13 / 25),
      sq_nonneg (u * v)]
  linarith

/-! ## 2. `5T1` Azimuth & Mid-Dihedral Ratio Bounds (`dih2(Ear 1) ≥ 0.322`) -/

theorem ph_5T1_az_ge {y1 y2 y3 d : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hd : 301 / 100 ≤ d) (hD : 0 ≤ deltaY y1 y2 y3 d 2 2) : (17536 / 10000 : ℝ) ≤ dihY y1 y2 y3 d 2
      2 := by
  have hmain : ∀ a1 a2 a3 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63
    / 25) → a2 ≤ a3 →
      (37 / 200 : ℝ) ^ 2 * (4 * (a1 * a1) * deltaY a1 a2 a3 (301 / 100) 2 2) ≤ deltaX4 (a1 * a1) (a2
        * a2) (a3 * a3) ((301 / 100) * (301 / 100)) (2 * 2) (2 * 2) ^ 2 := fun a1 a2 a3 ha1 ha2 ha3
        h23 => by
    have hx : (tBox boxPh5T1AzRatio).mem ![a1, a2, a3, 301 / 100, 2, 2] := mem_tBox_of_6_ph (by
      simpa [boxPh5T1AzRatio, vec6_0_ph, qr_val_2_ph, qr_val_252_ph] using ha1) (by simpa
      [boxPh5T1AzRatio, vec6_1_ph, qr_val_2_ph, qr_val_252_ph] using ha2)
      (by simpa [boxPh5T1AzRatio, vec6_2_ph, qr_val_2_ph, qr_val_252_ph] using ha3) (by simp
        [boxPh5T1AzRatio, vec6_3_ph, qr_val_301_ph]) (by simp [boxPh5T1AzRatio, vec6_4_ph,
        qr_val_2_ph]) (by simp [boxPh5T1AzRatio, vec6_5_ph, qr_val_2_ph])
    have hres := dihRatioPolyDirect_pos_ph (qrToQ (mkQ 1369 40000) : ℝ)
      (siMul56 phSiFour (siPackQR56 (mkQ 1369 40000)))
      (V2Sound.siMem_mul56 ((by
        unfold V2Sound.siMem phSiFour Kepler.Nli.Engines.LpCompact.pSNat56
        norm_num) : V2Sound.siMem phSiFour 4) (V2Sound.siMem_packQR56 (mkQ 1369 40000)))
      boxPh5T1AzRatio [(1, 2)] treePh5T1AzRatio certPh5T1AzRatio ![a1, a2, a3, 301 / 100, 2, 2] hx
        (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h23)
    simp only [dihRatioPolyTarget56, show (qrToQ (mkQ 1369 40000) : ℝ) = (37 / 200 : ℝ) ^ 2 by
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ], Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hres; linarith
  have hsq301 : (37 / 200 : ℝ) ^ 2 * (4 * (y1 * y1) * deltaY y1 y2 y3 (301 / 100) 2 2) ≤ deltaX4 (y1
    * y1) (y2 * y2) (y3 * y3) ((301 / 100) * (301 / 100)) (2 * 2) (2 * 2) ^ 2 := by
    rcases le_total y2 y3 with h23 | h32
    · exact hmain y1 y2 y3 h1 h2 h3 h23
    · have hs := hmain y1 y3 y2 h1 h3 h2 h32
      rwa [show deltaY y1 y3 y2 (301 / 100) 2 2 = deltaY y1 y2 y3 (301 / 100) 2 2 by
        unfold deltaY deltaX
        ring,
      show deltaX4 (y1 * y1) (y3 * y3) (y2 * y2) ((301 / 100) * (301 / 100)) (2 * 2) (2 * 2) =
        deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) ((301 / 100) * (301 / 100)) (2 * 2) (2 * 2) by
          unfold deltaX4
          ring] at hs
  have hD_le := ear_deltaY_anti_le h1 h2 h3 le_rfl hd
  have hd4_301 : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) ((301 / 100) * (301 / 100)) (2 * 2) (2 * 2) <
    0 := by have := ear_deltaX4_0_neg h1 h2 h3 le_rfl; norm_num at this ⊢; exact this
  have hd4_d : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (d * d) (2 * 2) (2 * 2) < 0 := by
    have hneg := ear_deltaX4_0_neg h1 h2 h3 hd
    norm_num at hneg ⊢
    exact hneg
  have hd4_anti : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (d * d) (2 * 2) (2 * 2) ≤ deltaX4 (y1 * y1)
    (y2 * y2) (y3 * y3) ((301 / 100) * (301 / 100)) (2 * 2) (2 * 2) := by
    have hid : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (d * d) (2 * 2) (2 * 2) - deltaX4 (y1 * y1) (y2
      * y2) (y3 * y3) ((301 / 100) * (301 / 100)) (2 * 2) (2 * 2) = -(2 * (y1 * y1)) * (d * d - (301
      / 100) * (301 / 100)) := by unfold deltaX4; ring
    nlinarith only [hid, h1.1, show 0 ≤ d * d - (301 / 100) * (301 / 100) by nlinarith only [hd]]
  have hsq_d : (37 / 200 : ℝ) ^ 2 * (4 * (y1 * y1) * deltaY y1 y2 y3 d 2 2) ≤ deltaX4 (y1 * y1) (y2
    * y2) (y3 * y3) (d * d) (2 * 2) (2 * 2) ^ 2 := by
    nlinarith only [hsq301,
      show (37 / 200 : ℝ) ^ 2 * (4 * (y1 * y1) * deltaY y1 y2 y3 d 2 2) ≤ (37 / 200 : ℝ) ^ 2 * (4 *
        (y1 * y1) * deltaY y1 y2 y3 (301 / 100) 2 2) by nlinarith only [hD_le, h1.1],
      show deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) ((301 / 100) * (301 / 100)) (2 * 2) (2 * 2) ^ 2 ≤
        deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (d * d) (2 * 2) (2 * 2) ^ 2 by nlinarith only
        [hd4_301, hd4_anti]]
  have hdih := dihY_ge_pi_div_two_add_arctan_of_ratio (by linarith) (by norm_num) hD hd4_d hsq_d
  have hatan := arctan_ge_poly7 (show (0 : ℝ) ≤ 37 / 200 by norm_num)
  have hpi := Real.pi_gt_d4
  norm_num at hatan
  linarith

theorem ph_5T1_mid_dih_le {y1 y2 y3 d1 d2 : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 /
  25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hd1 : 301 / 100 ≤ d1 ∧ d1 ≤ 3237 / 1000) (hd2 : 301 / 100 ≤ d2 ∧ d2 ≤ 3237 / 1000) : dihY y1 y2
      y3 2 d1 d2 ≤ (11090 / 10000 : ℝ) := by
  have hmain : ∀ a1 a2 a3 e1 e2 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧
    a3 ≤ 63 / 25) → (301 / 100 ≤ e1 ∧ e1 ≤ 3237 / 1000) → (301 / 100 ≤ e2 ∧ e2 ≤ 3237 / 1000) → a2 ≤
    a3 →
      (498 / 1000 : ℝ) ^ 2 * (4 * (a1 * a1) * deltaY a1 a2 a3 2 e1 e2) ≤ deltaX4 (a1 * a1) (a2 * a2)
        (a3 * a3) (2 * 2) (e1 * e1) (e2 * e2) ^ 2 := fun a1 a2 a3 e1 e2 ha1 ha2 ha3 he1 he2 h23 =>
        by
    have hx : (tBox boxPh5T1MidDihRatio).mem ![a1, a2, a3, 2, e1, e2] := mem_tBox_of_6_ph (by simpa
      [boxPh5T1MidDihRatio, vec6_0_ph, qr_val_2_ph, qr_val_252_ph] using ha1) (by simpa
      [boxPh5T1MidDihRatio, vec6_1_ph, qr_val_2_ph, qr_val_252_ph] using ha2)
      (by simpa [boxPh5T1MidDihRatio, vec6_2_ph, qr_val_2_ph, qr_val_252_ph] using ha3) (by simp
        [boxPh5T1MidDihRatio, vec6_3_ph, qr_val_2_ph])
      (by simpa [boxPh5T1MidDihRatio, vec6_4_ph, qr_val_301_ph, qr_val_3237_ph] using he1) (by simpa
        [boxPh5T1MidDihRatio, vec6_5_ph, qr_val_301_ph, qr_val_3237_ph] using he2)
    have hres := dihRatioPolyDirect_pos_ph (qrToQ (mkQ 62001 250000) : ℝ)
      (siMul56 phSiFour (siPackQR56 (mkQ 62001 250000)))
      (V2Sound.siMem_mul56 ((by
        unfold V2Sound.siMem phSiFour Kepler.Nli.Engines.LpCompact.pSNat56
        norm_num) : V2Sound.siMem phSiFour 4) (V2Sound.siMem_packQR56 (mkQ 62001 250000)))
      boxPh5T1MidDihRatio [(1, 2)] treePh5T1MidDihRatio certPh5T1MidDihRatio ![a1, a2, a3, 2, e1,
        e2] hx (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h23)
    simp only [dihRatioPolyTarget56, show (qrToQ (mkQ 62001 250000) : ℝ) = (498 / 1000 : ℝ) ^ 2 by
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ], Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hres; linarith
  have hsq : (498 / 1000 : ℝ) ^ 2 * (4 * (y1 * y1) * deltaY y1 y2 y3 2 d1 d2) ≤ deltaX4 (y1 * y1)
    (y2 * y2) (y3 * y3) (2 * 2) (d1 * d1) (d2 * d2) ^ 2 := by
    rcases le_total y2 y3 with h23 | h32
    · exact hmain y1 y2 y3 d1 d2 h1 h2 h3 hd1 hd2 h23
    · have hs := hmain y1 y3 y2 d2 d1 h1 h3 h2 hd2 hd1 h32
      rwa [show deltaY y1 y3 y2 2 d2 d1 = deltaY y1 y2 y3 2 d1 d2 by unfold deltaY deltaX; ring,
        show deltaX4 (y1 * y1) (y3 * y3) (y2 * y2) (2 * 2) (d2 * d2) (d1 * d1) =
          deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (2 * 2) (d1 * d1) (d2 * d2) by
            unfold deltaX4
            ring] at hs
  have hDpos : 0 < deltaY y1 y2 y3 2 d1 d2 := by
    have h := deltaX_gt_of_allCorners5 (x1 := y1 * y1) (x2 := y2 * y2) (x3 := y3 * y3) (x4 := 2 * 2)
      (x5 := d1 * d1) (x6 := d2 * d2) 1000000 144 4000000 6350400 4000000 6350400 4000000 6350400
      4000000 4000000 9060100 10478169 9060100 10478169
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by push_cast; constructor <;> nlinarith only [h1.1, h1.2]) (by push_cast; constructor <;>
        nlinarith only [h2.1, h2.2]) (by push_cast; constructor <;> nlinarith only [h3.1, h3.2]) (by
        push_cast; norm_num) (by push_cast; constructor <;> nlinarith only [hd1.1, hd1.2]) (by
        push_cast; constructor <;> nlinarith only [hd2.1, hd2.2])
    unfold deltaY; norm_num at h ⊢; linarith
  have hd4_pos : 0 < deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (2 * 2) (d1 * d1) (d2 * d2) := by
    have h := negDeltaX4_lt_of_allCorners5 (x1 := y1 * y1) (x2 := y2 * y2) (x3 := y3 * y3) (x4 := 2
      * 2) (x5 := d1 * d1) (x6 := d2 * d2) 1000000 0 4000000 6350400 4000000 6350400 4000000 6350400
      4000000 4000000 9060100 10478169 9060100 10478169
      (by decide +kernel) (by decide +kernel)
      (by push_cast; constructor <;> nlinarith only [h1.1, h1.2])
      (by push_cast; constructor <;> nlinarith only [h2.1, h2.2])
      (by push_cast; constructor <;> nlinarith only [h3.1, h3.2])
      (by push_cast; norm_num)
      (by push_cast; constructor <;> nlinarith only [hd1.1, hd1.2])
      (by push_cast; constructor <;> nlinarith only [hd2.1, hd2.2])
    norm_num at h ⊢; linarith
  have hdih := dihY_le_pi_div_two_sub_arctan_of_ratio (by linarith) (by norm_num) hDpos hd4_pos hsq
  have hatan := arctan_ge_poly7 (show (0 : ℝ) ≤ 498 / 1000 by norm_num)
  have hpi := Real.pi_lt_d4
  norm_num at hatan
  linarith

/-! ## 3. `5T1` Ear 1 & Ear 2 Piecewise-Linear Lower Bounds -/

/-- First affine term in the minimum bounding the pentagon ear score in case A. -/
noncomputable def ph5A1 (y1 y2 d : ℝ) : ℝ := 80 / 1000 + (14 / 100) * (y1 + y2 - 4) - (30 / 100) *
  (d - 301 / 100)
/-- Second affine term in the minimum bounding the pentagon ear score in case A. -/
noncomputable def ph5A2 (y1 y2 d : ℝ) : ℝ := 90 / 1000 + (46 / 100) * (y1 + y2 - 4) - (94 / 100) *
  (d - 301 / 100)
/-- First affine term in the minimum bounding the pentagon ear score in case B. -/
noncomputable def ph5B1 (y1 y2 d : ℝ) : ℝ := 15 / 1000 + (14 / 100) * (y1 + y2 - 4) - (10 / 100) *
  (d - 301 / 100)
/-- Second affine term in the minimum bounding the pentagon ear score in case B. -/
noncomputable def ph5B2 (y1 y2 d : ℝ) : ℝ := 65 / 1000 + (64 / 100) * (y1 + y2 - 4) - (110 / 100) *
  (d - 301 / 100)

private lemma ear5_box_ok {box : CBox6} {lo0 hi0 lo12 hi12 : OxI.QR} {a1 a2 a3 lo0r hi0r hi12r : ℝ}
    (hb : box = ⟨vec6 lo0 lo12 lo12 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 hi0 hi12 hi12 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩⟩)
    (ha1 : lo0r ≤ a1 ∧ a1 ≤ hi0r) (ha2 : 2 ≤ a2 ∧ a2 ≤ hi12r) (ha3 : 2 ≤ a3 ∧ a3 ≤ hi12r)
    (hlo0 : (qrToQ lo0 : ℝ) = lo0r := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ])
    (hhi0 : (qrToQ hi0 : ℝ) = hi0r := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ])
    (hlo12 : (qrToQ lo12 : ℝ) = 2 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ])
    (hhi12 : (qrToQ hi12 : ℝ) = hi12r := by norm_num [qrToQ,
      Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ])
    (hpos0 : 0 < lo0r := by norm_num) :
    (tBox box).mem ![a1, a2, a3, 2, 2, 2] ∧ (∀ z, (tBox box).mem z → ∀ i : Fin 3, 0 < z ⟨i.val, by
      omega⟩) := by
  subst hb
  refine ⟨mem_tBox_of_6_ph (by simpa [vec6_0_ph, hlo0, hhi0] using ha1) (by simpa [vec6_1_ph, hlo12,
    hhi12] using ha2)
      (by simpa [vec6_2_ph, hlo12, hhi12] using ha3) (by simp [vec6_3_ph, qr_val_2_ph]) (by simp
          [vec6_4_ph, qr_val_2_ph]) (by simp [vec6_5_ph, qr_val_2_ph]),
    fun z hz i => by fin_cases i <;> [exact lt_of_lt_of_le hpos0 (by simpa [vec6_0_ph, hlo0] using
      (mem_tBox_coord_ph hz 0).1);
      exact lt_of_lt_of_le zero_lt_two (by simpa [vec6_1_ph, hlo12] using (mem_tBox_coord_ph hz
        1).1);
      exact lt_of_lt_of_le zero_lt_two (by simpa [vec6_2_ph, hlo12] using (mem_tBox_coord_ph hz
        2).1)]⟩

private lemma ear5_j3_spec {box : CBox6} (hposb : ∀ z, (tBox box).mem z → ∀ i : Fin 3, 0 < z ⟨i.val,
  by omega⟩)
    (hbd : ∀ z, (tBox box).mem z → (2 ≤ z 0 ∧ z 0 ≤ 63 / 25) ∧ (2 ≤ z 1 ∧ z 1 ≤ 63 / 25) ∧ (2 ≤ z 2
      ∧ z 2 ≤ 63 / 25))
    (ha : (mkSBox56 box).a.a3 = false ∧ (mkSBox56 box).a.a4 = false ∧ (mkSBox56 box).a.a5 = false)
    (d3_0 s3_0 s3_1 c0 cy1 cy2 c3 : OxI.QR)
    (hd_bd : ∀ z, (tBox box).mem z → 301 / 100 ≤ lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ
      s3_1 : ℝ) z ∧
      lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) z < 4) :
    PhDirectSpec box (fun bx t s => (evPh3EarSolQR d3_0 s3_0 s3_1 c0 (mkQ 0 1) cy1 cy2 c3 bx t
      s).map (j3ToSJet bx.a))
      (lin3DDirectTaumTarget (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
        2 0 2 0 (qrToQ c0 : ℝ) (qrToQ (mkQ 0 1) : ℝ) (qrToQ cy1 : ℝ) (qrToQ cy2 : ℝ) (qrToQ c3 : ℝ))
          :=
  evPh3EarSolQR_spec d3_0 s3_0 s3_1 c0 (mkQ 0 1) cy1 cy2 c3 box ha hposb
    (fun z hz => by linarith [(hd_bd z hz).1])
    (fun z hz => by obtain ⟨a0, a1, _⟩ := hbd z hz; rw [show (4 : ℝ) = 2 * 2 by norm_num]; exact
      upsX_pos_of_pent_face a0 a1 (by norm_num : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 3237 / 1000))
    (fun z hz => by
      obtain ⟨_, a1, a2⟩ := hbd z hz; have hd := hd_bd z hz
      rw [show upsX (z 1 * z 1) (z 2 * z 2) (lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 :
        ℝ) z ^ 2) =
        (z 1 + z 2 + lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) z) *
        (z 1 + z 2 - lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) z) *
        (z 1 - z 2 + lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) z) *
        (z 2 - z 1 + lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) z) by
          unfold upsX
          ring]
      have h1 : 0 < z 1 + z 2 - lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) z := by
        linarith [a1.1, a2.1, hd.2]
      by_contra hnp
      exact absurd hnp (not_not.mpr (mul_pos (mul_pos (mul_pos (by linarith) h1) (by linarith)) (by
        linarith))))
    (fun z hz => by obtain ⟨a0, _, a2⟩ := hbd z hz; rw [show (4 : ℝ) = 2 * 2 by norm_num]; exact
      upsX_pos_of_pent_face a0 a2 (by norm_num : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 3237 / 1000))
    (fun z hz => by obtain ⟨a0, a1, a2⟩ := hbd z hz; have hd := hd_bd z hz; exact
      fj_twoEulerAY_pos_of_ear_d_le_4 a0 a1 a2 ⟨by linarith, hd.2.le⟩)

private lemma ear5_box_a_false {box : CBox6} {lo0 hi0 lo12 hi12 : OxI.QR}
    (hb : box = ⟨vec6 lo0 lo12 lo12 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 hi0 hi12 hi12 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩⟩)
      :
    (mkSBox56 box).a.a3 = false ∧ (mkSBox56 box).a.a4 = false ∧ (mkSBox56 box).a.a5 = false := by
  subst hb; simp [mkSBox56, mkSBox56K, vec6_3_ph, vec6_4_ph, vec6_5_ph,
    Kepler.Nli.Engines.OxCompact.qrRad, packQRUpNat56K]; rfl

private lemma ear5_sym23 {P : ℝ → ℝ → ℝ → ℝ → Prop}
    (hswap : ∀ y1 y2 y3 d, P y1 y3 y2 d → P y1 y2 y3 d)
    {y1 y2 y3 d : ℝ} (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hord : ∀ a2 a3, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → a2 ≤ a3 → P y1 a2 a3 d) :
    P y1 y2 y3 d :=
  (le_total y2 y3).elim (hord y2 y3 h2 h3) (fun h32 => hswap y1 y2 y3 d (hord y3 y2 h3 h2 h32))

private lemma ear5_disj2_taum {box : CBox6} {tree : LpTreeL2Plus} {a1 a2 a3 d : ℝ} (h23 : a2 ≤ a3)
    (hx : (tBox box).mem ![a1, a2, a3, 2, 2, 2]) (hposb : ∀ z, (tBox box).mem z → ∀ i : Fin 3, 0 < z
      ⟨i.val, by omega⟩)
    (hbd : ∀ z, (tBox box).mem z → (2 ≤ z 0 ∧ z 0 ≤ 63 / 25) ∧ (2 ≤ z 1 ∧ z 1 ≤ 63 / 25) ∧ (2 ≤ z 2
      ∧ z 2 ≤ 63 / 25))
    (ha : (mkSBox56 box).a.a3 = false ∧ (mkSBox56 box).a.a4 = false ∧ (mkSBox56 box).a.a5 = false)
    (d3_0 s3_0 s3_1 c0 cy1 cy2 c3 c0' cy1' cy2' c3' : OxI.QR) (hd : (qrToQ d3_0 : ℝ) + (qrToQ s3_0 :
      ℝ) * a1 + (qrToQ s3_1 : ℝ) * (a2 + a3) = d)
    (hd_bd : ∀ z, (tBox box).mem z → 301 / 100 ≤ lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ
      s3_1 : ℝ) z ∧
      lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) z < 4)
    (hD : 0 < deltaY a1 a2 a3 d 2 2) (hchk : checkPhTree3 [evPh3EarSolQR d3_0 s3_0 s3_1 c0 (mkQ 0 1)
        cy1 cy2 c3,
      evPh3EarSolQR d3_0 s3_0 s3_1 c0' (mkQ 0 1) cy1' cy2' c3'] [(1, 2)] box tree = true) :
    0 < taum a1 a2 a3 d 2 2 + ((qrToQ c0 : ℝ) + (qrToQ cy1 : ℝ) * a2 + (qrToQ cy2 : ℝ) * a3 + (qrToQ
      c3 : ℝ) * d) ∨
    0 < taum a1 a2 a3 d 2 2 + ((qrToQ c0' : ℝ) + (qrToQ cy1' : ℝ) * a2 + (qrToQ cy2' : ℝ) * a3 +
      (qrToQ c3' : ℝ) * d) := by
  have h0 : (qrToQ (mkQ 0 1) : ℝ) = 0 := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hres := disj2_j3_sound ha (ear5_j3_spec hposb hbd ha d3_0 s3_0 s3_1 c0 cy1 cy2 c3 hd_bd)
    (ear5_j3_spec hposb hbd ha d3_0 s3_0 s3_1 c0' cy1' cy2' c3' hd_bd) [(1, 2)] tree hchk ![a1, a2,
      a3, 2, 2, 2] hx
    (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h23)
  simp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, h0, zero_mul, add_zero, hd, hD, ↓reduceIte] at hres
  simpa only [add_assoc] using hres

private lemma ear5_disj3_taum {box : CBox6} {tree : LpTreeL2Plus} {a1 a2 a3 d : ℝ} (h23 : a2 ≤ a3)
    (hx : (tBox box).mem ![a1, a2, a3, 2, 2, 2]) (hposb : ∀ z, (tBox box).mem z → ∀ i : Fin 3, 0 < z
      ⟨i.val, by omega⟩)
    (hbd : ∀ z, (tBox box).mem z → (2 ≤ z 0 ∧ z 0 ≤ 63 / 25) ∧ (2 ≤ z 1 ∧ z 1 ≤ 63 / 25) ∧ (2 ≤ z 2
      ∧ z 2 ≤ 63 / 25))
    (ha : (mkSBox56 box).a.a3 = false ∧ (mkSBox56 box).a.a4 = false ∧ (mkSBox56 box).a.a5 = false)
    (d3_0 s3_0 s3_1 c0 cy1 cy2 c3 c0' cy1' cy2' c3' cl l1 l2 : OxI.QR) (hd : (qrToQ d3_0 : ℝ) +
      (qrToQ s3_0 : ℝ) * a1 + (qrToQ s3_1 : ℝ) * (a2 + a3) = d)
    (hd_bd : ∀ z, (tBox box).mem z → 301 / 100 ≤ lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ
      s3_1 : ℝ) z ∧
      lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) z < 4)
    (hD : 0 < deltaY a1 a2 a3 d 2 2) (hchk : checkPhTree3 [evPh3EarSolQR d3_0 s3_0 s3_1 c0 (mkQ 0 1)
        cy1 cy2 c3,
      evPh3EarSolQR d3_0 s3_0 s3_1 c0' (mkQ 0 1) cy1' cy2' c3', evPh3LinearQR cl (mkQ 0 1) l1 l2]
        [(1, 2)] box tree = true) :
    0 < taum a1 a2 a3 d 2 2 + ((qrToQ c0 : ℝ) + (qrToQ cy1 : ℝ) * a2 + (qrToQ cy2 : ℝ) * a3 + (qrToQ
      c3 : ℝ) * d) ∨
    0 < taum a1 a2 a3 d 2 2 + ((qrToQ c0' : ℝ) + (qrToQ cy1' : ℝ) * a2 + (qrToQ cy2' : ℝ) * a3 +
      (qrToQ c3' : ℝ) * d) ∨
    0 < (qrToQ cl : ℝ) + (qrToQ l1 : ℝ) * a2 + (qrToQ l2 : ℝ) * a3 := by
  have h0 : (qrToQ (mkQ 0 1) : ℝ) = 0 := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hres := disj3_j3_sound ha (ear5_j3_spec hposb hbd ha d3_0 s3_0 s3_1 c0 cy1 cy2 c3 hd_bd)
    (ear5_j3_spec hposb hbd ha d3_0 s3_0 s3_1 c0' cy1' cy2' c3' hd_bd) (evPh3LinearQR_spec box ha cl
      (mkQ 0 1) l1 l2)
    [(1, 2)] tree hchk ![a1, a2, a3, 2, 2, 2] hx (fun p hp => by
        simp only [List.mem_singleton] at hp
        subst hp
        exact h23)
  simp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, h0, zero_mul, add_zero, hd, hD, ↓reduceIte] at hres
  simpa only [add_assoc] using hres

private lemma ear5_delta_disj2 {box : CBox6} {tree : LpTreeL2Plus} {a1 a2 a3 d : ℝ} (h23 : a2 ≤ a3)
    (hx : (tBox box).mem ![a1, a2, a3, 2, 2, 2]) (d0 s0 s1 cGoal cl l1 l2 : OxI.QR) (neg : Bool)
    (hd : (qrToQ d0 : ℝ) + (qrToQ s0 : ℝ) * a1 + (qrToQ s1 : ℝ) * (a2 + a3) = d)
    (hchk : checkPhTreeDirect [evPhLin3DDelta d0 s0 s1 (mkQ 2 1) (mkQ 0 1) (mkQ 2 1) (mkQ 0 1) cGoal
        neg,
      evPhLinear cl (mkQ 0 1) l1 l2 (mkQ 0 1) (mkQ 0 1) (mkQ 0 1)] [(1, 2)] box tree = true) :
    (if neg then deltaY a1 a2 a3 d 2 2 < (qrToQ cGoal : ℝ) else (qrToQ cGoal : ℝ) < deltaY a1 a2 a3
      d 2 2) ∨ 0 < (qrToQ cl : ℝ) + (qrToQ l1 : ℝ) * a2 + (qrToQ l2 : ℝ) * a3 := by
  have h0 : (qrToQ (mkQ 0 1) : ℝ) = 0 := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have h2 : (qrToQ (mkQ 2 1) : ℝ) = 2 := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hres := disj2_direct56_sound (lin3DDeltaDirect_spec_ph box d0 s0 s1 (mkQ 2 1) (mkQ 0 1) (mkQ
    2 1) (mkQ 0 1) cGoal neg)
    (linearDirect_spec_ph box cl (mkQ 0 1) l1 l2 (mkQ 0 1) (mkQ 0 1) (mkQ 0 1)) [(1, 2)] tree hchk
      ![a1, a2, a3, 2, 2, 2] hx
    (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h23)
  simp only [lin3DDeltaTarget, lin3DDeltaVal, lin3Dd3, lin3Dd4, lin3Dd5, linearTarget56,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    h0, h2, zero_mul, add_zero, hd] at hres
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hres ⊢ <;> rcases hres with h | h <;>
    [left; right; left; right] <;> linarith

private lemma ear5_delta_3237_pos {a1 a2 a3 : ℝ} {c h1hi : ℤ}
    (ha1 : 2 ≤ a1 ∧ a1 * a1 ≤ (h1hi : ℝ) / 1000000) (ha2 : 2 ≤ a2 ∧ a2 ≤ 63 / 25) (ha3 : 2 ≤ a3 ∧ a3
      ≤ 63 / 25) (hc : 0 < c)
    (hchk : allCorners6At5 (fun b1 b2 b3 b4 b5 b6 => decide (c * 1000000 * 1000000 * 1000000 <
      deltaXZ5 b1 b2 b3 b4 b5 b6))
      4000000 h1hi 4000000 6350400 4000000 6350400 10478169 10478169 4000000 4000000 4000000 4000000
        = true) :
    0 < deltaY a1 a2 a3 (3237 / 1000) 2 2 := by
  have h := deltaX_gt_of_allCorners5 (x1 := a1 * a1) (x2 := a2 * a2) (x3 := a3 * a3) (x4 := (3237 /
    1000) * (3237 / 1000)) (x5 := 2 * 2) (x6 := 2 * 2)
    1000000 c 4000000 h1hi 4000000 6350400 4000000 6350400 10478169 10478169 4000000 4000000 4000000
      4000000
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hchk
    (by push_cast; constructor <;> nlinarith only [ha1.1, ha1.2]) (by push_cast; constructor <;>
      nlinarith only [ha2.1, ha2.2]) (by push_cast; constructor <;> nlinarith only [ha3.1, ha3.2])
      (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold deltaY; have : (0 : ℝ) < c := by exact_mod_cast hc
  linarith

private lemma ear5_quasi_2seg {a1 a2 a3 e d_lo d_hi slope intercept : ℝ}
    (ha1 : 2 ≤ a1 ∧ a1 ≤ 63 / 25) (ha2 : 2 ≤ a2 ∧ a2 ≤ 63 / 25) (ha3 : 2 ≤ a3 ∧ a3 ≤ 63 / 25)
    (hs : 0 ≤ slope) (hd_lo : 301 / 100 ≤ d_lo) (hlo : d_lo ≤ e) (hhi : e ≤ d_hi) (hD : 0 < deltaY
      a1 a2 a3 d_hi 2 2)
    (h1 : intercept - slope * (d_lo - 301 / 100) ≤ taum a1 a2 a3 d_lo 2 2)
    (h2 : intercept - slope * (d_hi - 301 / 100) ≤ taum a1 a2 a3 d_hi 2 2) :
    intercept - slope * (e - 301 / 100) ≤ taum a1 a2 a3 e 2 2 := by
  have hq := taum_ear_quasiconcave_Icc ha1 ha2 ha3 hs hd_lo hlo hhi hD
  have := le_trans (le_min (by linarith : intercept + slope * (301 / 100) ≤ taum a1 a2 a3 d_lo 2 2 +
    slope * d_lo)
    (by linarith : intercept + slope * (301 / 100) ≤ taum a1 a2 a3 d_hi 2 2 + slope * d_hi)) hq;
      linarith

private lemma ear5_301_cert {box : CBox6} {tree : LpTreeL2Plus}
    {a1 a2 a3 : ℝ} (ha1 : 2 ≤ a1 ∧ a1 ≤ 63 / 25) (ha2 : 2 ≤ a2 ∧ a2 ≤ 63 / 25) (ha3 : 2 ≤ a3 ∧ a3 ≤
      63 / 25)
    (h23 : a2 ≤ a3) (c0 cy1 cy2 c3 : OxI.QR) (hx : (tBox box).mem ![a1, a2, a3, 2, 2, 2])
    (hposb : ∀ z, (tBox box).mem z → ∀ i : Fin 3, 0 < z ⟨i.val, by omega⟩)
    (hbd : ∀ z, (tBox box).mem z → (2 ≤ z 0 ∧ z 0 ≤ 63 / 25) ∧ (2 ≤ z 1 ∧ z 1 ≤ 63 / 25) ∧ (2 ≤ z 2
      ∧ z 2 ≤ 63 / 25))
    (ha : (mkSBox56 box).a.a3 = false ∧ (mkSBox56 box).a.a4 = false ∧ (mkSBox56 box).a.a5 = false)
    (hchk : checkPhTree3 [evPh3EarSolQR (mkQ 301 100) (mkQ 0 1) (mkQ 0 1) c0 (mkQ 0 1) cy1 cy2 c3]
      [(1, 2)] box tree = true) :
    0 < taum a1 a2 a3 (301 / 100) 2 2 + ((qrToQ c0 : ℝ) + (qrToQ cy1 : ℝ) * a2 + (qrToQ cy2 : ℝ) *
      a3 + (qrToQ c3 : ℝ) * (301 / 100)) := by
  have hsp := ear5_j3_spec hposb hbd ha (mkQ 301 100) (mkQ 0 1) (mkQ 0 1) c0 cy1 cy2 c3
    (fun z _ => by simp only [lin3Dd3]; norm_num [mkQ, qrToQ,
      Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ])
  have hres := checkPhTree3_single_sound ha hsp [(1, 2)] tree hchk ![a1, a2, a3, 2, 2, 2] hx (fun p
    hp => by simp only [List.mem_singleton] at hp; subst hp; exact h23)
  have hD301 : 0 < deltaY a1 a2 a3 (301 / 100) 2 2 := ear_deltaY_pos_of_le_308 ha1 ha2 ha3 le_rfl
    (by linarith)
  simp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hres
  norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres ⊢
  split_ifs at hres with hDpos
  · linarith
  · exact absurd hD301 hDpos

private lemma ear5_kink_cert {box : CBox6} {tree : LpTreeL2Plus}
    {a1 a2 a3 dk : ℝ} (h23 : a2 ≤ a3) (hx : (tBox box).mem ![a1, a2, a3, 2, 2, 2])
    (hposb : ∀ z, (tBox box).mem z → ∀ i : Fin 3, 0 < z ⟨i.val, by omega⟩)
    (hbd : ∀ z, (tBox box).mem z → (2 ≤ z 0 ∧ z 0 ≤ 63 / 25) ∧ (2 ≤ z 1 ∧ z 1 ≤ 63 / 25) ∧ (2 ≤ z 2
      ∧ z 2 ≤ 63 / 25))
    (ha : (mkSBox56 box).a.a3 = false ∧ (mkSBox56 box).a.a4 = false ∧ (mkSBox56 box).a.a5 = false)
      (d3_0 c0 cy1 cy2 c3 cl : OxI.QR)
    (hdk : (qrToQ d3_0 : ℝ) + (1 / 2 : ℝ) * (a2 + a3) = dk) (hDdk : 0 < deltaY a1 a2 a3 dk 2 2) (hs
      : -(qrToQ cl : ℝ) ≥ a2 + a3)
    (hd_bd : ∀ z, (tBox box).mem z → 301 / 100 ≤ lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ (mkQ 0 1) : ℝ)
      (qrToQ (mkQ 1 2) : ℝ) z ∧
      lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ (mkQ 0 1) : ℝ) (qrToQ (mkQ 1 2) : ℝ) z < 4)
    (hchk : checkPhTree3 [evPh3EarSolQR d3_0 (mkQ 0 1) (mkQ 1 2) c0 (mkQ 0 1) cy1 cy2 c3,
       evPh3LinearQR cl (mkQ 0 1) (mkQ 1 1) (mkQ 1 1)] [(1, 2)] box tree = true) :
    0 < taum a1 a2 a3 dk 2 2 + ((qrToQ c0 : ℝ) + (qrToQ cy1 : ℝ) * a2 + (qrToQ cy2 : ℝ) * a3 +
      (qrToQ c3 : ℝ) * dk) := by
  have hq0 : (qrToQ (mkQ 0 1) : ℝ) = 0 := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hq1 : (qrToQ (mkQ 1 1) : ℝ) = 1 := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hq12 : (qrToQ (mkQ 1 2) : ℝ) = 1 / 2 := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  rcases disj2_j3_sound ha (ear5_j3_spec hposb hbd ha d3_0 (mkQ 0 1) (mkQ 1 2) c0 cy1 cy2 c3 hd_bd)
      (evPh3LinearQR_spec box ha cl (mkQ 0 1) (mkQ 1 1) (mkQ 1 1))
      [(1, 2)] tree hchk ![a1, a2, a3, 2, 2, 2] hx (fun p hp => by
        simp only [List.mem_singleton] at hp
        subst hp
        exact h23) with hm | hl
  · dsimp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5] at hm
    simp only [hq0, hq12, zero_mul, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hm
    have hD' : 0 < deltaY a1 a2 a3 ((qrToQ d3_0 : ℝ) + 1 / 2 * (a2 + a3)) 2 2 := by rw [hdk]; exact
      hDdk
    simp only [hD', ↓reduceIte] at hm; rw [hdk] at hm; linarith
  · simp only [hq0, hq1, zero_mul, one_mul, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hl; linarith

theorem ph_5T1_ear1_ge {y1 y2 y3 d : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hd : 301 / 100 ≤ d ∧ d ≤ 3237 / 1000) (hD : 0 ≤ deltaY y1 y2 y3 d 2 2) (hdih : (322 / 1000 : ℝ)
      ≤ dihY y2 y1 y3 2 d 2) :
    min (ph5A1 y2 y3 d) (ph5A2 y2 y3 d) ≤ taum y1 y2 y3 d 2 2 := by
  have hD20_corner : 9 / 4 ≤ y1 → y2 + y3 < 432 / 100 → 20 ≤ deltaY y1 y2 y3 d 2 2 := fun hy1 hs =>
    deltaY_ge_20_of_dih2_ge_0322 (by linarith) (by linarith) h2.1 (by linarith) h3.1 (by linarith)
      (by linarith) (by linarith) hD (by linarith)
  refine ear5_sym23 (P := fun a b c e => (9 / 4 ≤ a → b + c < 432 / 100 → 20 ≤ deltaY a b c e 2 2) →
    min (ph5A1 b c e) (ph5A2 b c e) ≤ taum a b c e 2 2)
    (fun a b c e H h20 => by
      rw [taum_swap23_5]
      have H' := H (fun hy1 hs => by
        rw [show deltaY a c b e 2 2 = deltaY a b c e 2 2 by unfold deltaY deltaX; ring]
        exact h20 hy1 (by linarith))
      rwa [show ph5A1 c b e = ph5A1 b c e by unfold ph5A1; ring, show ph5A2 c b e = ph5A2 b c e by
        unfold ph5A2; ring] at H')
    h2 h3 (fun a2 a3 ha2 ha3 h23 hD20_c => ?_) hD20_corner
  have hstd_bd : ∀ (b : CBox6), (b.lo 0 = ⟨2, 0⟩ ∧ b.hi 0 = ⟨63, 24⟩ ∧ b.lo 1 = ⟨2, 0⟩ ∧ b.hi 1 =
    ⟨63, 24⟩ ∧ b.lo 2 = ⟨2, 0⟩ ∧ b.hi 2 = ⟨63, 24⟩) →
      ∀ z, (tBox b).mem z → (2 ≤ z 0 ∧ z 0 ≤ 63 / 25) ∧ (2 ≤ z 1 ∧ z 1 ≤ 63 / 25) ∧ (2 ≤ z 2 ∧ z 2 ≤
        63 / 25) := fun b hb z hz => by
    rcases hb with ⟨l0, h0', l1, h1', l2, h2'⟩
    exact ⟨by simpa [l0, h0', qr_val_2_ph, qr_val_252_ph] using mem_tBox_coord_ph hz 0,
      by simpa [l1, h1', qr_val_2_ph, qr_val_252_ph] using mem_tBox_coord_ph hz 1,
      by simpa [l2, h2', qr_val_2_ph, qr_val_252_ph] using mem_tBox_coord_ph hz 2⟩
  have h301 : ph5A1 a2 a3 (301 / 100) ≤ taum y1 a2 a3 (301 / 100) 2 2 := by
    obtain ⟨hx, hposb⟩ := ear5_box_ok (box := boxPh5T1Ear1At301) rfl h1 ha2 ha3
    have hc := ear5_301_cert h1 ha2 ha3 h23 (mkQ (-423) 1000) (mkQ (-7) 50) (mkQ (-7) 50) (mkQ 3 10)
      hx hposb
      (hstd_bd _ (by simp [boxPh5T1Ear1At301, vec6_0_ph, vec6_1_ph, vec6_2_ph])) (ear5_box_a_false
        rfl) certPh5T1Ear1_301
    norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hc; unfold ph5A1; linarith
  have hclose : ∀ d_hi : ℝ, d ≤ d_hi → 0 < deltaY y1 a2 a3 d_hi 2 2 → (4423 / 1000 < a2 + a3 → d_hi
    ≤ 3237 / 1000) →
      (ph5A1 a2 a3 d_hi ≤ taum y1 a2 a3 d_hi 2 2 ∨ ph5A2 a2 a3 d_hi ≤ taum y1 a2 a3 d_hi 2 2) → min
        (ph5A1 a2 a3 d) (ph5A2 a2 a3 d) ≤ taum y1 a2 a3 d 2 2 := by
    intro d_hi hed hDhi hcap hhi_bd
    rcases hhi_bd with hhi1 | hhi2
    · exact le_trans (min_le_left _ _) (ear5_quasi_2seg h1 ha2 ha3 (by norm_num) le_rfl hd.1 hed
      hDhi (by unfold ph5A1 at h301; exact h301) (by unfold ph5A1 at hhi1; exact hhi1))
    · set dk := (1641 / 1600 : ℝ) + (1 / 2) * (a2 + a3)
      by_cases hs : 4423 / 1000 < a2 + a3
      · have hA1_le : ph5A1 a2 a3 d_hi ≤ ph5A2 a2 a3 d_hi := by
          unfold ph5A1 ph5A2
          have := hcap hs
          linarith
        exact le_trans (min_le_left _ _) (ear5_quasi_2seg h1 ha2 ha3 (by norm_num) le_rfl hd.1 hed
          hDhi (by unfold ph5A1 at h301; exact h301) (by unfold ph5A1 at hA1_le; linarith))
      · push Not at hs; have hdk_ge : 301 / 100 ≤ dk := by dsimp only [dk]; linarith
        have hDdk : 0 < deltaY y1 a2 a3 dk 2 2 := ear_deltaY_pos_of_le_308 h1 ha2 ha3 hdk_ge (by
          dsimp only [dk]; linarith)
        have hdk_bd : ph5A1 a2 a3 dk ≤ taum y1 a2 a3 dk 2 2 := by
          obtain ⟨hx, hposb⟩ := ear5_box_ok (box := boxPh5T1Ear1Kink) rfl h1 ha2 ha3
          have hkbd := hstd_bd boxPh5T1Ear1Kink (by simp [boxPh5T1Ear1Kink, vec6_0_ph, vec6_1_ph,
            vec6_2_ph])
          have hc := ear5_kink_cert (dk := dk) h23 hx hposb hkbd (ear5_box_a_false rfl) (mkQ 1641
            1600) (mkQ (-423) 1000) (mkQ (-7) 50) (mkQ (-7) 50) (mkQ 3 10) (mkQ (-4423) 1000)
            (by dsimp only [dk]; norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) hDdk
              (by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]; linarith)
            (fun z hz => by obtain ⟨_, z1, z2⟩ := hkbd z hz; dsimp only [lin3Dd3]; norm_num [mkQ,
              qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]; constructor <;> linarith)
            certPh5T1Ear1_Kink
          norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hc; unfold ph5A1; dsimp
            only [dk] at hc ⊢; linarith
        have hdk_eq_A : ph5A1 a2 a3 dk = ph5A2 a2 a3 dk := by
          unfold ph5A1 ph5A2
          dsimp only [dk]
          ring
        rcases le_total d dk with hed1 | hed2
        · exact le_trans (min_le_left _ _) (ear5_quasi_2seg h1 ha2 ha3 (by norm_num) le_rfl hd.1
          hed1 hDdk (by unfold ph5A1 at h301; exact h301) (by unfold ph5A1 at hdk_bd; exact hdk_bd))
        · rw [hdk_eq_A] at hdk_bd; exact le_trans (min_le_right _ _) (ear5_quasi_2seg h1 ha2 ha3 (by
          norm_num) hdk_ge hed2 hed hDhi (by unfold ph5A2 at hdk_bd; exact hdk_bd) (by
            unfold ph5A2 at hhi2
            exact hhi2))
  by_cases hlow1 : y1 ≤ 9 / 4
  · have hD32 := ear5_delta_3237_pos (c := 20) (h1hi := 5062500) ⟨h1.1, by nlinarith only [h1.1,
    hlow1]⟩ ha2 ha3 (by decide +kernel) (by decide +kernel)
    obtain ⟨hx, hposb⟩ := ear5_box_ok (box := boxPh5T1Ear1At3237A) rfl ⟨h1.1, hlow1⟩ ha2 ha3
    have hbdA : ∀ z, (tBox boxPh5T1Ear1At3237A).mem z → (2 ≤ z 0 ∧ z 0 ≤ 63 / 25) ∧ (2 ≤ z 1 ∧ z 1 ≤
      63 / 25) ∧ (2 ≤ z 2 ∧ z 2 ≤ 63 / 25) := fun z hz => by
      have c0 := mem_tBox_coord_ph hz 0; have c1 := mem_tBox_coord_ph hz 1; have c2 :=
        mem_tBox_coord_ph hz 2
      simp only [boxPh5T1Ear1At3237A, vec6_0_ph, vec6_1_ph, vec6_2_ph,
        qr_val_2_ph, qr_val_252_ph] at c0 c1 c2
      norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at c0; exact ⟨⟨c0.1, by linarith⟩,
        c1, c2⟩
    have hd3 := ear5_disj2_taum h23 hx hposb hbdA (ear5_box_a_false rfl) (mkQ 3237 1000) (mkQ 0 1)
      (mkQ 0 1) (mkQ (-423) 1000) (mkQ (-7) 50) (mkQ (-7) 50) (mkQ 3 10) (mkQ (-5397) 5000) (mkQ
      (-23) 50) (mkQ (-23) 50) (mkQ 47 50)
      (by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ])
      (fun z _ => by simp only [lin3Dd3]; norm_num [mkQ, qrToQ,
        Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) hD32 certPh5T1Ear1_3237A
    norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hd3
    exact hclose (3237 / 1000) hd.2 hD32 (fun _ => le_rfl)
      (hd3.imp (fun h => by unfold ph5A1; linarith) (fun h => by unfold ph5A2; linarith))
  · push Not at hlow1
    by_cases hs32 : 432 / 100 ≤ a2 + a3
    · have hD32 := ear_deltaY_pos_of_le_308 (d := 3237 / 1000) h1 ha2 ha3 (by norm_num) (by
      linarith)
      obtain ⟨hx, hposb⟩ := ear5_box_ok (box := boxPh5T1Ear1At3237B) rfl ⟨hlow1.le, h1.2⟩ ha2 ha3
      have hbdB : ∀ z, (tBox boxPh5T1Ear1At3237B).mem z → (2 ≤ z 0 ∧ z 0 ≤ 63 / 25) ∧ (2 ≤ z 1 ∧ z 1
        ≤ 63 / 25) ∧ (2 ≤ z 2 ∧ z 2 ≤ 63 / 25) := fun z hz => by
        have c0 := mem_tBox_coord_ph hz 0; have c1 := mem_tBox_coord_ph hz 1; have c2 :=
          mem_tBox_coord_ph hz 2
        simp only [boxPh5T1Ear1At3237B, vec6_0_ph, vec6_1_ph, vec6_2_ph, qr_val_2_ph, qr_val_252_ph]
          at c0 c1 c2
        norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at c0; exact ⟨⟨by linarith, c0.2⟩,
          c1, c2⟩
      have hd3 := ear5_disj3_taum h23 hx hposb hbdB (ear5_box_a_false rfl) (mkQ 3237 1000) (mkQ 0 1)
        (mkQ 0 1) (mkQ (-423) 1000) (mkQ (-7) 50) (mkQ (-7) 50) (mkQ 3 10) (mkQ (-5397) 5000) (mkQ
        (-23) 50) (mkQ (-23) 50) (mkQ 47 50) (mkQ 108 25) (mkQ (-1) 1) (mkQ (-1) 1)
        (by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ])
        (fun z _ => by simp only [lin3Dd3]; norm_num [mkQ, qrToQ,
          Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) hD32 certPh5T1Ear1_3237B
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hd3; exact hclose (3237 /
        1000) hd.2 hD32 (fun _ => le_rfl) (hd3.elim (fun h => .inl (by unfold ph5A1; linarith))
        (Or.elim · (fun h => .inr (by unfold ph5A2; linarith)) (fun h => False.elim (by linarith))))
    · push Not at hs32; have ha2_32 : a2 ≤ 58 / 25 := by linarith
      have ha3_32 : a3 ≤ 58 / 25 := by linarith
      set dL := (6117 / 2500 : ℝ) - (37 / 50) * y1 + (31 / 50) * (a2 + a3); have hdL_ge : 301 / 100
        ≤ dL := by dsimp only [dL]; linarith
      have hDL1 : 0 < deltaY y1 a2 a3 dL 2 2 := by
        obtain ⟨hx, _⟩ := ear5_box_ok (box := boxPh5T1Ear1L20D1) rfl ⟨hlow1.le, h1.2⟩ ⟨ha2.1,
          ha2_32⟩ ⟨ha3.1, ha3_32⟩
        have hres := ear5_delta_disj2 (d := dL) h23 hx (mkQ 6117 2500) (mkQ (-37) 50) (mkQ 31 50)
          (mkQ 1 1) (mkQ (-108) 25) (mkQ 1 1) (mkQ 1 1) false (by
            norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
            dsimp only [dL]
            ring) certPh5T1Ear1_L20D1
        norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres
        dsimp only [dL] at *
        rcases hres with h | h <;> linarith
      have he_le_dL : d ≤ dL := by
        obtain ⟨hx, _⟩ := ear5_box_ok (box := boxPh5T1Ear1L20D2) rfl ⟨hlow1.le, h1.2⟩ ⟨ha2.1,
          ha2_32⟩ ⟨ha3.1, ha3_32⟩
        have hres := ear5_delta_disj2 (d := dL) h23 hx (mkQ 6117 2500) (mkQ (-37) 50) (mkQ 31 50)
          (mkQ 20 1) (mkQ (-108) 25) (mkQ 1 1) (mkQ 1 1) true (by
            norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
            dsimp only [dL]
            ring) certPh5T1Ear1_L20D2
        norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres
        have hDL20 : deltaY y1 a2 a3 dL 2 2 < 20 := by dsimp only [dL] at *; rcases hres with h | h
          <;> linarith
        have hD20 := hD20_c hlow1.le hs32
        by_contra hgt
        push Not at hgt
        linarith [ear56_deltaY_strictAnti h1 ha2 ha3 hdL_ge hgt]
      obtain ⟨hx, hposb⟩ := ear5_box_ok (box := boxPh5T1Ear1L20T) rfl ⟨hlow1.le, h1.2⟩ ⟨ha2.1,
        ha2_32⟩ ⟨ha3.1, ha3_32⟩
      have hbdL : ∀ z, (tBox boxPh5T1Ear1L20T).mem z → (9 / 4 ≤ z 0 ∧ z 0 ≤ 63 / 25) ∧ (2 ≤ z 1 ∧ z
        1 ≤ 58 / 25) ∧ (2 ≤ z 2 ∧ z 2 ≤ 58 / 25) := fun z hz => by
        have c0 := mem_tBox_coord_ph hz 0; have c1 := mem_tBox_coord_ph hz 1; have c2 :=
          mem_tBox_coord_ph hz 2
        simp only [boxPh5T1Ear1L20T, vec6_0_ph, vec6_1_ph, vec6_2_ph] at c0 c1 c2
        norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at c0 c1 c2; exact ⟨c0, c1, c2⟩
      have hd3 := ear5_disj3_taum h23 hx hposb
        (fun z hz => by obtain ⟨a0, z1, z2⟩ := hbdL z hz; exact ⟨⟨by linarith, a0.2⟩, ⟨z1.1, by
          linarith⟩, ⟨z2.1, by linarith⟩⟩)
        (ear5_box_a_false rfl) (mkQ 6117 2500) (mkQ (-37) 50) (mkQ 31 50) (mkQ (-5397) 5000) (mkQ
          (-23) 50) (mkQ (-23) 50) (mkQ 47 50) (mkQ (-423) 1000) (mkQ (-7) 50) (mkQ (-7) 50) (mkQ 3
          10) (mkQ (-108) 25) (mkQ 1 1) (mkQ 1 1)
        (by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]; dsimp only [dL]; ring)
        (fun z hz => by obtain ⟨a0, z1, z2⟩ := hbdL z hz; dsimp only [lin3Dd3]; norm_num [mkQ,
          qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]; constructor <;> linarith)
        hDL1 certPh5T1Ear1_L20T
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hd3; exact hclose dL he_le_dL
        hDL1 (fun h => absurd h (by linarith)) (hd3.elim (fun h => .inr (by unfold ph5A2; linarith))
        (Or.elim · (fun h => .inl (by unfold ph5A1; linarith)) (fun h => False.elim (by linarith))))

theorem ph_5T1_ear2_ge {y1 y2 y3 d : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
  (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hd : 301 / 100 ≤ d ∧ d ≤ 3237 / 1000) (hD : 0 ≤ deltaY y1 y2 y3 d 2 2) : min (ph5B1 y2 y3 d)
      (ph5B2 y2 y3 d) ≤ taum y1 y2 y3 d 2 2 := by
  refine ear5_sym23 (P := fun a b c e => 0 ≤ deltaY a b c e 2 2 → min (ph5B1 b c e) (ph5B2 b c e) ≤
    taum a b c e 2 2) (fun a b c e H h' => by
    rw [taum_swap23_5]; rw [show deltaY a b c e 2 2 = deltaY a c b e 2 2 by
      unfold deltaY deltaX
      ring] at h'
    have H' := H h'; rwa [show ph5B1 c b e = ph5B1 b c e by unfold ph5B1; ring, show ph5B2 c b e =
      ph5B2 b c e by unfold ph5B2; ring] at H') h2 h3 (fun a2 a3 ha2 ha3 h23 hD' => ?_) hD
  have hstd_bd : ∀ (b : CBox6), (b.lo 0 = ⟨2, 0⟩ ∧ b.hi 0 = ⟨63, 24⟩ ∧ b.lo 1 = ⟨2, 0⟩ ∧ b.hi 1 =
    ⟨63, 24⟩ ∧ b.lo 2 = ⟨2, 0⟩ ∧ b.hi 2 = ⟨63, 24⟩) →
      ∀ z, (tBox b).mem z → (2 ≤ z 0 ∧ z 0 ≤ 63 / 25) ∧ (2 ≤ z 1 ∧ z 1 ≤ 63 / 25) ∧ (2 ≤ z 2 ∧ z 2 ≤
        63 / 25) := fun b hb z hz => by
    rcases hb with ⟨l0, h0', l1, h1', l2, h2'⟩
    exact ⟨by simpa [l0, h0', qr_val_2_ph, qr_val_252_ph] using mem_tBox_coord_ph hz 0,
      by simpa [l1, h1', qr_val_2_ph, qr_val_252_ph] using mem_tBox_coord_ph hz 1,
      by simpa [l2, h2', qr_val_2_ph, qr_val_252_ph] using mem_tBox_coord_ph hz 2⟩
  have h301 : ph5B1 a2 a3 (301 / 100) ≤ taum y1 a2 a3 (301 / 100) 2 2 := by
    obtain ⟨hx, hposb⟩ := ear5_box_ok (box := boxPh5T1Ear2At301) rfl h1 ha2 ha3
    have hc := ear5_301_cert h1 ha2 ha3 h23 (mkQ 61 250) (mkQ (-7) 50) (mkQ (-7) 50) (mkQ 1 10) hx
      hposb
      (hstd_bd _ (by simp [boxPh5T1Ear2At301, vec6_0_ph, vec6_1_ph, vec6_2_ph])) (ear5_box_a_false
        rfl) certPh5T1Ear2_301
    norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hc; unfold ph5B1; linarith
  set dk := (53 / 50 : ℝ) + (1 / 2) * (a2 + a3)
  have hdk_ge : 301 / 100 ≤ dk := by
    dsimp only [dk]
    linarith
  have hDdk : 0 < deltaY y1 a2 a3 dk 2 2 :=
    ear_deltaY_pos_of_le_308 h1 ha2 ha3 hdk_ge (by
      dsimp only [dk]
      linarith)
  have hdk_eq_B : ph5B1 a2 a3 dk = ph5B2 a2 a3 dk := by unfold ph5B1 ph5B2; dsimp only [dk]; ring
  have hkink_bd : a2 + a3 ≤ 4355 / 1000 → ph5B1 a2 a3 dk ≤ taum y1 a2 a3 dk 2 2 := fun hs => by
    obtain ⟨hx, hposb⟩ := ear5_box_ok (box := boxPh5T1Ear2Kink) rfl h1 ha2 ha3
    have hkbd := hstd_bd boxPh5T1Ear2Kink (by simp [boxPh5T1Ear2Kink, vec6_0_ph, vec6_1_ph,
      vec6_2_ph])
    have hc := ear5_kink_cert (dk := dk) h23 hx hposb hkbd (ear5_box_a_false rfl) (mkQ 53 50) (mkQ
      61 250) (mkQ (-7) 50) (mkQ (-7) 50) (mkQ 1 10) (mkQ (-871) 200)
      (by dsimp only [dk]; norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) hDdk (by
        norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]; linarith)
      (fun z hz => by obtain ⟨_, z1, z2⟩ := hkbd z hz; dsimp only [lin3Dd3]; norm_num [mkQ, qrToQ,
        Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]; constructor <;> linarith)
      certPh5T1Ear2_Kink
    norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hc; unfold ph5B1; dsimp only
      [dk] at hc ⊢; linarith
  have hclose32 : 0 < deltaY y1 a2 a3 (3237 / 1000) 2 2 → (ph5B1 a2 a3 (3237 / 1000) ≤ taum y1 a2 a3
    (3237 / 1000) 2 2 ∨ ph5B2 a2 a3 (3237 / 1000) ≤ taum y1 a2 a3 (3237 / 1000) 2 2) → min (ph5B1 a2
    a3 d) (ph5B2 a2 a3 d) ≤ taum y1 a2 a3 d 2 2 := fun hD32 hhi => by
    rcases hhi with h1' | h2'
    · exact le_trans (min_le_left _ _) (ear5_quasi_2seg h1 ha2 ha3 (by norm_num) le_rfl hd.1 hd.2
      hD32 (by unfold ph5B1 at h301; exact h301) (by unfold ph5B1 at h1'; exact h1'))
    · by_cases hs : 4355 / 1000 < a2 + a3
      · have hB1_le : ph5B1 a2 a3 (3237 / 1000) ≤ ph5B2 a2 a3 (3237 / 1000) := by
          unfold ph5B1 ph5B2
          linarith
        exact le_trans (min_le_left _ _) (ear5_quasi_2seg h1 ha2 ha3 (by norm_num) le_rfl hd.1 hd.2
          hD32 (by unfold ph5B1 at h301; exact h301) (by unfold ph5B1 at hB1_le; linarith))
      · push Not at hs; have hdk_b := hkink_bd hs
        rcases le_total d dk with hed1 | hed2
        · exact le_trans (min_le_left _ _) (ear5_quasi_2seg h1 ha2 ha3 (by norm_num) le_rfl hd.1
          hed1 hDdk (by unfold ph5B1 at h301; exact h301) (by unfold ph5B1 at hdk_b; exact hdk_b))
        · rw [hdk_eq_B] at hdk_b
          exact le_trans (min_le_right _ _)
            (ear5_quasi_2seg h1 ha2 ha3 (by norm_num) hdk_ge hed2 hd.2 hD32
              (by unfold ph5B2 at hdk_b; exact hdk_b) (by unfold ph5B2 at h2'; exact h2'))
  by_cases hlow1 : y1 ≤ 117 / 50
  · have hD32 := ear5_delta_3237_pos (c := 2) (h1hi := 5475600) ⟨h1.1, by nlinarith only [h1.1,
    hlow1]⟩ ha2 ha3 (by decide +kernel) (by decide +kernel)
    obtain ⟨hx, hposb⟩ := ear5_box_ok (box := boxPh5T1Ear2At3237A) rfl ⟨h1.1, hlow1⟩ ha2 ha3
    have hbdA : ∀ z, (tBox boxPh5T1Ear2At3237A).mem z → (2 ≤ z 0 ∧ z 0 ≤ 63 / 25) ∧ (2 ≤ z 1 ∧ z 1 ≤
      63 / 25) ∧ (2 ≤ z 2 ∧ z 2 ≤ 63 / 25) := fun z hz => by
      have c0 := mem_tBox_coord_ph hz 0; have c1 := mem_tBox_coord_ph hz 1; have c2 :=
        mem_tBox_coord_ph hz 2
      simp only [boxPh5T1Ear2At3237A, vec6_0_ph, vec6_1_ph, vec6_2_ph,
        qr_val_2_ph, qr_val_252_ph] at c0 c1 c2
      norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at c0; exact ⟨⟨c0.1, by linarith⟩,
        c1, c2⟩
    have hd3 := ear5_disj2_taum h23 hx hposb hbdA (ear5_box_a_false rfl) (mkQ 3237 1000) (mkQ 0 1)
      (mkQ 0 1) (mkQ 61 250) (mkQ (-7) 50) (mkQ (-7) 50) (mkQ 1 10) (mkQ (-102) 125) (mkQ (-16) 25)
      (mkQ (-16) 25) (mkQ 11 10)
      (by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ])
      (fun z _ => by simp only [lin3Dd3]; norm_num [mkQ, qrToQ,
        Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) hD32 certPh5T1Ear2_3237A
    norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hd3; exact hclose32 hD32
      (hd3.imp (fun h => by unfold ph5B1; linarith) (fun h => by unfold ph5B2; linarith))
  · push Not at hlow1
    by_cases hs32 : 432 / 100 ≤ a2 + a3
    · have hD32 := ear_deltaY_pos_of_le_308 (d := 3237 / 1000) h1 ha2 ha3 (by norm_num) (by
      linarith)
      obtain ⟨hx, hposb⟩ := ear5_box_ok (box := boxPh5T1Ear2At3237B) rfl ⟨hlow1.le, h1.2⟩ ha2 ha3
      have hbdB : ∀ z, (tBox boxPh5T1Ear2At3237B).mem z → (2 ≤ z 0 ∧ z 0 ≤ 63 / 25) ∧ (2 ≤ z 1 ∧ z 1
        ≤ 63 / 25) ∧ (2 ≤ z 2 ∧ z 2 ≤ 63 / 25) := fun z hz => by
        have c0 := mem_tBox_coord_ph hz 0; have c1 := mem_tBox_coord_ph hz 1; have c2 :=
          mem_tBox_coord_ph hz 2
        simp only [boxPh5T1Ear2At3237B, vec6_0_ph, vec6_1_ph, vec6_2_ph, qr_val_2_ph, qr_val_252_ph]
          at c0 c1 c2
        norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at c0; exact ⟨⟨by linarith, c0.2⟩,
          c1, c2⟩
      have hd3 := ear5_disj3_taum h23 hx hposb hbdB (ear5_box_a_false rfl) (mkQ 3237 1000) (mkQ 0 1)
        (mkQ 0 1) (mkQ 61 250) (mkQ (-7) 50) (mkQ (-7) 50) (mkQ 1 10) (mkQ (-102) 125) (mkQ (-16)
        25) (mkQ (-16) 25) (mkQ 11 10) (mkQ 108 25) (mkQ (-1) 1) (mkQ (-1) 1)
        (by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ])
        (fun z _ => by simp only [lin3Dd3]; norm_num [mkQ, qrToQ,
          Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) hD32 certPh5T1Ear2_3237B
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hd3
      apply hclose32 hD32
      rcases hd3 with h | h | h
      · left
        unfold ph5B1
        linarith
      · right
        unfold ph5B2
        linarith
      · exfalso
        linarith
    · push Not at hs32; have ha2_32 : a2 ≤ 58 / 25 := by linarith
      have ha3_32 : a3 ≤ 58 / 25 := by linarith
      have hdk_b := hkink_bd (by linarith)
      rcases le_total d dk with hed1 | hed2
      · exact le_trans (min_le_left _ _) (ear5_quasi_2seg h1 ha2 ha3 (by norm_num) le_rfl hd.1 hed1
        hDdk (by unfold ph5B1 at h301; exact h301) (by unfold ph5B1 at hdk_b; exact hdk_b))
      · set dLB2 := (9926 / 3125 : ℝ) - (483 / 500) * y1 + (291 / 500) * (a2 + a3)
        have hDLB2 : 0 ≤ deltaY y1 a2 a3 dLB2 2 2 := by
          obtain ⟨hx, _⟩ := ear5_box_ok (box := boxPh5T1Ear2FlatB2) rfl ⟨hlow1.le, h1.2⟩ ⟨ha2.1,
            ha2_32⟩ ⟨ha3.1, ha3_32⟩
          have hres := ear5_delta_disj2 (d := dLB2) h23 hx (mkQ 9926 3125) (mkQ (-483) 500) (mkQ 291
            500) (mkQ 0 1) (mkQ (-108) 25) (mkQ 1 1) (mkQ 1 1) false (by
              norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
              dsimp only [dLB2]
              ring) certPh5T1Ear2_FlatB2
          norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres
          dsimp only [dLB2] at *
          rcases hres with h | h <;> linarith
        have hflat := taum_ear_quasiconcave_to_flat_nonneg (B := 65 / 1000 + (64 / 100) * (a2 + a3 -
          4) + (110 / 100) * (301 / 100)) h1 ha2 ha3 (show (0 : ℝ) ≤ 110 / 100 by norm_num) hdk_ge
          hed2 hD' (by dsimp only [dLB2]; linarith) hDLB2 (by
            rw [hdk_eq_B] at hdk_b
            unfold ph5B2 at hdk_b
            linarith) (by dsimp only [dLB2]; linarith)
        exact le_trans (min_le_right _ _) (by unfold ph5B2; linarith)

/-! ## 4. `5T1_Mid` (4 Disjunctive Cases `A1B1..A2B2`) & Full `poly5G_5T1_ge_0616` -/

theorem ph_5T1_mid_ge {y0 y1 y2 d1 d2 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd1 : 301 / 100 ≤ d1 ∧ d1 ≤ 3237 / 1000) (hd2 : 301 / 100 ≤ d2 ∧ d2 ≤ 3237 / 1000) :
    (616 / 1000 : ℝ) - min (ph5A1 y0 y1 d2) (ph5A2 y0 y1 d2) - min (ph5B1 y0 y2 d1) (ph5B2 y0 y2 d1)
      ≤
      taum y0 y1 y2 2 d1 d2 := by
  have hx : (tBox boxPh5T1MidA1B1).mem ![y0, y1, y2, 2, d1, d2] := mem_tBox_of_6_ph
    (by simpa [boxPh5T1MidA1B1, vec6_0_ph, qr_val_2_ph, qr_val_252_ph] using h0)
    (by simpa [boxPh5T1MidA1B1, vec6_1_ph, qr_val_2_ph, qr_val_252_ph] using h1)
    (by simpa [boxPh5T1MidA1B1, vec6_2_ph, qr_val_2_ph, qr_val_252_ph] using h2)
    (by simp [boxPh5T1MidA1B1, vec6_3_ph, qr_val_2_ph])
    (by simpa [boxPh5T1MidA1B1, vec6_4_ph, qr_val_301_ph, qr_val_3237_ph] using hd1)
    (by simpa [boxPh5T1MidA1B1, vec6_5_ph, qr_val_301_ph, qr_val_3237_ph] using hd2)
  have hbounds : ∀ z, (tBox boxPh5T1MidA1B1).mem z →
      (2 ≤ z 0 ∧ z 0 ≤ 63 / 25) ∧ (2 ≤ z 1 ∧ z 1 ≤ 63 / 25) ∧ (2 ≤ z 2 ∧ z 2 ≤ 63 / 25) ∧
      (2 ≤ z 3 ∧ z 3 ≤ 63 / 25) ∧ (63 / 25 ≤ z 4 ∧ z 4 ≤ 3237 / 1000) ∧ (63 / 25 ≤ z 5 ∧ z 5 ≤ 3237
        / 1000) := fun z hz => by
    have c0 := mem_tBox_coord_ph hz 0; have c1 := mem_tBox_coord_ph hz 1; have c2 :=
      mem_tBox_coord_ph hz 2
    have c3 := mem_tBox_coord_ph hz 3; have c4 := mem_tBox_coord_ph hz 4; have c5 :=
      mem_tBox_coord_ph hz 5
    simp only [boxPh5T1MidA1B1, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph,
      qr_val_2_ph, qr_val_252_ph, qr_val_301_ph, qr_val_3237_ph] at c0 c1 c2 c3 c4 c5
    exact ⟨c0, c1, c2, ⟨c3.1, by linarith⟩, ⟨by linarith [c4.1], c4.2⟩, ⟨by linarith [c5.1], c5.2⟩⟩
  have hpos : ∀ z, (tBox boxPh5T1MidA1B1).mem z → ∀ i : Fin 6, 0 < z i := fun z hz i => by
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hbounds z hz; fin_cases i <;> dsimp <;> linarith
  have goMid : ∀ (box : CBox6) (c0 cy0 cy1 cy2 cy4 cy5 c1 l1_0 l1_1 l1_4 l1_5 c2 l2_0 l2_2 l2_4 l2_5
    : OxI.QR) (tree : LpTreeL2Plus),
      box = boxPh5T1MidA1B1 → checkPhTree5 [evPh5EulerMid5 c0 cy0 cy1 cy2 cy4 cy5, evPh5LinearQR c1
        l1_0 l1_1 (mkQ 0 1) l1_4 l1_5,
        evPh5LinearQR c2 l2_0 (mkQ 0 1) l2_2 l2_4 l2_5] [] box tree = true →
      0 < taum y0 y1 y2 2 d1 d2 + ((qrToQ c0 : ℝ) + (y0 * (qrToQ cy0 : ℝ) + y1 * (qrToQ cy1 : ℝ) +
        y2 * (qrToQ cy2 : ℝ) + d1 * (qrToQ cy4 : ℝ) + d2 * (qrToQ cy5 : ℝ))) ∨
      0 < (qrToQ c1 : ℝ) + (qrToQ l1_0 : ℝ) * y0 + (qrToQ l1_1 : ℝ) * y1 + (qrToQ l1_4 : ℝ) * d1 +
        (qrToQ l1_5 : ℝ) * d2 ∨
      0 < (qrToQ c2 : ℝ) + (qrToQ l2_0 : ℝ) * y0 + (qrToQ l2_2 : ℝ) * y2 + (qrToQ l2_4 : ℝ) * d1 +
        (qrToQ l2_5 : ℝ) * d2 :=
    fun box c0 cy0 cy1 cy2 cy4 cy5 c1 l1_0 l1_1 l1_4 l1_5 c2 l2_0 l2_2 l2_4 l2_5 tree hbeq hchk =>
      by
      subst hbeq
      have ha3 : (mkSBox56 boxPh5T1MidA1B1).a.a3 = false := by simp [mkSBox56, mkSBox56K,
        boxPh5T1MidA1B1, vec6_3_ph, Kepler.Nli.Engines.OxCompact.qrRad, packQRUpNat56K]; rfl
      have hspec := euler5_mid5_spec_j5 c0 cy0 cy1 cy2 cy4 cy5 boxPh5T1MidA1B1 ha3 hpos
        (fun z hz => by
          obtain ⟨z0, z1, _, _, _, z5⟩ := hbounds z hz
          exact upsX_pos_of_pent_face z0 z1 ⟨by linarith, z5.2⟩)
        (fun z hz => by
          obtain ⟨_, z1, z2, z3, _, _⟩ := hbounds z hz
          exact upsX_pos_of_pent_face z1 z2 ⟨z3.1, by linarith⟩)
        (fun z hz => by
          obtain ⟨z0, _, z2, _, z4, _⟩ := hbounds z hz
          exact upsX_pos_of_pent_face z0 z2 ⟨by linarith, z4.2⟩)
        (fun z hz => by
          obtain ⟨z0, z1, z2, _⟩ := hbounds z hz
          exact twoEulerAY_pos_of_pent_mid z0 z1 z2
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
      have h0q : (qrToQ (mkQ 0 1) : ℝ) = 0 := by norm_num [mkQ, qrToQ,
        Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
      rcases disj3_j5_sound ha3 hspec (evPh5LinearQR_spec boxPh5T1MidA1B1 ha3 c1 l1_0 l1_1 (mkQ 0 1)
        l1_4 l1_5)
          (evPh5LinearQR_spec boxPh5T1MidA1B1 ha3 c2 l2_0 (mkQ 0 1) l2_2 l2_4 l2_5) [] tree hchk
            ![y0, y1, y2, 2, d1, d2] hx (by simp) with h0' | h1' | h2'
      · left; simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_assoc]
        using h0'
      · right; left; simpa only [h0q, zero_mul, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] using h1'
      · right; right; simpa only [h0q, zero_mul, add_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] using h2'
  rcases le_total (ph5A1 y0 y1 d2) (ph5A2 y0 y1 d2) with hA | hA <;> rcases le_total (ph5B1 y0 y2
    d1) (ph5B2 y0 y2 d1) with hB | hB
  · rw [min_eq_left hA, min_eq_left hB]
    have hres := goMid boxPh5T1MidA1B1 (mkQ (-437) 1000) (mkQ 7 25) (mkQ 7 50) (mkQ 7 50) (mkQ (-1)
      10) (mkQ (-3) 10)
      (mkQ (-1641) 2500) (mkQ (-8) 25) (mkQ (-8) 25) (mkQ 0 1) (mkQ 16 25) (mkQ (-53) 50) (mkQ (-1)
        2) (mkQ (-1) 2) (mkQ 1 1) (mkQ 0 1) treePh5T1MidA1B1 rfl certPh5T1MidA1B1
    norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres; rcases hres with h0' |
      h1' | h2' <;> [unfold ph5A1 ph5B1; unfold ph5A1 ph5A2 at hA; unfold ph5B1 ph5B2 at hB] <;>
      linarith
  · rw [min_eq_left hA, min_eq_right hB]
    have hres := goMid boxPh5T1MidA1B2 (mkQ 623 1000) (mkQ 39 50) (mkQ 7 50) (mkQ 16 25) (mkQ (-11)
      10) (mkQ (-3) 10)
      (mkQ (-1641) 2500) (mkQ (-8) 25) (mkQ (-8) 25) (mkQ 0 1) (mkQ 16 25) (mkQ 53 50) (mkQ 1 2)
        (mkQ 1 2) (mkQ (-1) 1) (mkQ 0 1) treePh5T1MidA1B2 rfl certPh5T1MidA1B2
    norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres; rcases hres with h0' |
      h1' | h2' <;> [unfold ph5A1 ph5B2; unfold ph5A1 ph5A2 at hA; unfold ph5B1 ph5B2 at hB] <;>
      linarith
  · rw [min_eq_right hA, min_eq_left hB]
    have hres := goMid boxPh5T1MidA2B1 (mkQ 1097 5000) (mkQ 3 5) (mkQ 23 50) (mkQ 7 50) (mkQ (-1)
      10) (mkQ (-47) 50)
      (mkQ 1641 2500) (mkQ 8 25) (mkQ 8 25) (mkQ 0 1) (mkQ (-16) 25) (mkQ (-53) 50) (mkQ (-1) 2)
        (mkQ (-1) 2) (mkQ 1 1) (mkQ 0 1) treePh5T1MidA2B1 rfl certPh5T1MidA2B1
    norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres; rcases hres with h0' |
      h1' | h2' <;> [unfold ph5A2 ph5B1; unfold ph5A1 ph5A2 at hA; unfold ph5B1 ph5B2 at hB] <;>
      linarith
  · rw [min_eq_right hA, min_eq_right hB]
    have hres := goMid boxPh5T1MidA2B2 (mkQ 6397 5000) (mkQ 11 10) (mkQ 23 50) (mkQ 16 25) (mkQ
      (-11) 10) (mkQ (-47) 50)
      (mkQ 1641 2500) (mkQ 8 25) (mkQ 8 25) (mkQ 0 1) (mkQ (-16) 25) (mkQ 53 50) (mkQ 1 2) (mkQ 1 2)
        (mkQ (-1) 1) (mkQ 0 1) treePh5T1MidA2B2 rfl certPh5T1MidA2B2
    norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres; rcases hres with h0' |
      h1' | h2' <;> [unfold ph5A2 ph5B2; unfold ph5A1 ph5A2 at hA; unfold ph5B1 ph5B2 at hB] <;>
      linarith

lemma deltaY_nonneg_of_v3 (a b c : V3) :
    0 ≤ deltaY ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b) := by
  have h := four_det3_sq_eq_deltaX a b c; have hsq : ∀ x : ℝ, x * x = x ^ 2 := fun x => (sq x).symm
  unfold deltaY; simp only [hsq]; nlinarith [sq_nonneg (det3 a b c)]

theorem poly5G_5T1_ge_0616 {e0_hi d_min : ℝ} (he_hi : e0_hi ≤ 3.01) (hd_lo : 2 ≤ d_min)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min) (heq2 : ∀ i : Fin 5, dist (v i) (v (i + 1)) = 2)
      (hdiag : ∀ i : Fin 5, 3.01 ≤ dist (v i) (v (i + 2))) :
    (616 / 1000 : ℝ) ≤ tau5 v := by
  obtain ⟨j, hj2, hj3⟩ := vpwstho_pent_le_3237 v (fun i => le_of_eq (heq2 i))
  have hnorm : ∀ k : Fin 5, 2 ≤ ‖v k‖ ∧ ‖v k‖ ≤ 63 / 25 := fun k => ⟨(hv.1 k).1, by linarith [(hv.1
    k).2]⟩
  have hd02_lo : 301 / 100 ≤ dist (v j) (v (j + 2)) := by linarith [hdiag j]
  have hd03_lo : 301 / 100 ≤ dist (v j) (v (j + 3)) := by have := hdiag (j + 3); rw [add_assoc, show
    (3 : Fin 5) + 2 = 0 by decide, add_zero, dist_comm] at this; linarith
  have hd14_lo : 301 / 100 ≤ dist (v (j + 1)) (v (j + 4)) := by have := hdiag (j + 4); rw
    [add_assoc, show (4 : Fin 5) + 2 = 1 by decide, dist_comm] at this; linarith
  have hedg : ∀ a b c : Fin 5, a + 1 = b → c = j + b → dist (v (j + a)) (v c) = 2 := fun a b c hab
    hc => by subst hc; rw [← hab, ← add_assoc]; exact heq2 (j + a)
  have he01 : dist (v j) (v (j + 1)) = 2 := heq2 j
  have he12 := hedg 1 2 (j + 2) (by decide) rfl; have he23 := hedg 2 3 (j + 3) (by decide) rfl
  have he34 := hedg 3 4 (j + 4) (by decide) rfl; have he40 := hedg 4 0 j (by decide) (by rw
    [add_zero])
  have hD_az : 0 ≤ deltaY ‖v j‖ ‖v (j + 1)‖ ‖v (j + 4)‖ (dist (v (j + 1)) (v (j + 4))) 2 2 := by
    have h := deltaY_nonneg_of_v3 (v j) (v (j + 1)) (v (j + 4)); rwa [dist_comm (v j) (v (j + 4)),
    he40, he01] at h
  have haz : (17536 / 10000 : ℝ) ≤ poly5Angle v j := by
    rw [poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv j]; unfold dihTri; rw [dist_comm (v j) (v (j +
      4)), he40, he01]
    exact ph_5T1_az_ge (hnorm j) (hnorm (j + 1)) (hnorm (j + 4)) hd14_lo hD_az
  have hmid_dih : dihTri (v j) (v (j + 2)) (v (j + 3)) ≤ (11090 / 10000 : ℝ) := by
    unfold dihTri; rw [he23]; exact ph_5T1_mid_dih_le (hnorm j) (hnorm (j + 2)) (hnorm (j + 3))
      ⟨hd03_lo, by linarith [hj3]⟩ ⟨hd02_lo, by linarith [hj2]⟩
  have hfan := poly5G_fan_split he_hi hd_lo hv j
  have hD_ear1 : 0 ≤ deltaY ‖v (j + 1)‖ ‖v j‖ ‖v (j + 2)‖ (dist (v j) (v (j + 2))) 2 2 := by
    have h := deltaY_nonneg_of_v3 (v (j + 1)) (v j) (v (j + 2))
    rwa [he12, dist_comm (v (j + 1)) (v j),
    he01] at h
  have hD_ear2 : 0 ≤ deltaY ‖v (j + 4)‖ ‖v j‖ ‖v (j + 3)‖ (dist (v j) (v (j + 3))) 2 2 := by
    have h := deltaY_nonneg_of_v3 (v (j + 4)) (v j) (v (j + 3))
    rwa [dist_comm (v (j + 4)) (v (j + 3)),
    he34, he40] at h
  have htau_ear1 : tauTri (v (j + 1)) (v j) (v (j + 2)) = taum ‖v (j + 1)‖ ‖v j‖ ‖v (j + 2)‖ (dist
    (v j) (v (j + 2))) 2 2 := by unfold tauTri; rw [he12, dist_comm (v (j + 1)) (v j), he01]
  have htau_ear2 : tauTri (v (j + 4)) (v j) (v (j + 3)) = taum ‖v (j + 4)‖ ‖v j‖ ‖v (j + 3)‖ (dist
    (v j) (v (j + 3))) 2 2 := by unfold tauTri; rw [dist_comm (v (j + 4)) (v (j + 3)), he34, he40]
  have htau_mid : tauTri (v j) (v (j + 2)) (v (j + 3)) = taum ‖v j‖ ‖v (j + 2)‖ ‖v (j + 3)‖ 2 (dist
    (v j) (v (j + 3))) (dist (v j) (v (j + 2))) := by unfold tauTri; rw [he23]
  have hsum_dih : (6446 / 10000 : ℝ) ≤ dihTri (v j) (v (j + 1)) (v (j + 2)) + dihTri (v j) (v (j +
    3)) (v (j + 4)) := by unfold poly5Angle at haz; linarith
  rcases le_or_gt (322 / 1000 : ℝ) (dihTri (v j) (v (j + 1)) (v (j + 2))) with hd1 | hd1
  · have hE1 := ph_5T1_ear1_ge (hnorm (j + 1)) (hnorm j) (hnorm (j + 2)) ⟨hd02_lo, by linarith
    [hj2]⟩ hD_ear1 (by unfold dihTri at hd1; rwa [he12, he01] at hd1)
    have hE2 := ph_5T1_ear2_ge (hnorm (j + 4)) (hnorm j) (hnorm (j + 3)) ⟨hd03_lo, by linarith
      [hj3]⟩ hD_ear2
    have hM := ph_5T1_mid_ge (hnorm j) (hnorm (j + 2)) (hnorm (j + 3)) ⟨hd03_lo, by linarith [hj3]⟩
      ⟨hd02_lo, by linarith [hj2]⟩
    rw [hfan, htau_ear1, htau_ear2, htau_mid]; linarith
  · have hd2 : (322 / 1000 : ℝ) ≤ dihTri (v j) (v (j + 4)) (v (j + 3)) := by
      rw [dihTri_sym]
      linarith only [hd1, hsum_dih]
    have hE1 := ph_5T1_ear1_ge (hnorm (j + 4)) (hnorm j) (hnorm (j + 3)) ⟨hd03_lo, by linarith
      [hj3]⟩ hD_ear2
      (by unfold dihTri at hd2; rwa [dist_comm (v (j + 4)) (v (j + 3)), he34, dist_comm (v j) (v (j
        + 4)), he40] at hd2)
    have hE2 := ph_5T1_ear2_ge (hnorm (j + 1)) (hnorm j) (hnorm (j + 2)) ⟨hd02_lo, by linarith
      [hj2]⟩ hD_ear1
    have hM := ph_5T1_mid_ge (hnorm j) (hnorm (j + 3)) (hnorm (j + 2)) ⟨hd02_lo, by linarith [hj2]⟩
      ⟨hd03_lo, by linarith [hj3]⟩
    rw [taum_swap23_5] at hM; rw [hfan, htau_ear1, htau_ear2, htau_mid]; linarith

end Kepler.Text.Local.PentHexDirect
