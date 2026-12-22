/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Local.PentHexDirect.Analytic5T1
public import LeanPool.Kepler.Text.Local.PentHexDirect.Poly6Base
public import LeanPool.Kepler.Text.Local.PentHexDirect.Shards.CertSmall6
public import LeanPool.Kepler.Text.Local.PentHexDirect.Shards.Cert6Ear
public import LeanPool.Kepler.Text.Local.PentHexDirect.Shards.Cert6MidAll

/-!
# Analytic6T1

Kepler.Text.Local.PentHexDirect.Analytic6T1

  Complete `6T1` Analytic Bridge (`0.712 ≤ tau6 v` for all `6T1` configurations:
  all 6 perimeter edges = 2, all 6 short diagonals ≥ 3.01, `v ∈ Poly6 (301/100)`):
  1. `ph_6T1_ear_le_hi`: `0 ≤ deltaY y0 y1 y2 d 2 2 → d ≤ 7/4 + (11/25)*(y1 + y2)`.
  2. `ph_6T1_mid_delta_pos_301` & `ph_6T1_mid_delta_pos_of_le_173`.
  3. `ph_6T1_mid_dy4_pos`, `ph_6T1_mid_collapse_y4`, `ph_6T1_mid_collapse3`.
  4. `ph_6T1_ear_bucket` (`Fin 5` buckets via `Cert6Ear{0,B0,B1,B2,B3}`).
  5. `ph_6T1_mid_bucket` (`S_3` sorting + 35 ordered triples from `Cert6MidAll`).
  6. `poly6_6T1_ge_0712`.

  Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `LocalAuto2..38`
  imports.
-/

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open Kepler.Geom (V3)
open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ deltaXY)
open Kepler.Nli.Engines.LpCompact


/-! ## 1. Ear Infeasibility Bound (`d ≤ 7/4 + 11/25 * (y1 + y2)`) & Bucket Specs -/

/-- Affine upper bound on the diagonal used in the hexagon ear estimate. -/
noncomputable def ear6Hi (a b : ℝ) : ℝ := (7 / 4 : ℝ) + (11 / 25) * (a + b)

private abbrev Box6Pent (box : CBox6) (y0_hi : OxI.QR) : Prop :=
  box.lo 0 = ⟨2, 0⟩ ∧ box.hi 0 = y0_hi ∧ box.lo 1 = ⟨2, 0⟩ ∧ box.hi 1 = ⟨63, 24⟩ ∧
    box.lo 2 = ⟨2, 0⟩ ∧ box.hi 2 = ⟨63, 24⟩ ∧ box.lo 3 = ⟨2, 0⟩ ∧ box.hi 3 = ⟨2, 0⟩ ∧
    box.lo 4 = ⟨2, 0⟩ ∧ box.hi 4 = ⟨2, 0⟩ ∧ box.lo 5 = ⟨2, 0⟩ ∧ box.hi 5 = ⟨2, 0⟩

private lemma s3_sort {α : Type*} [LinearOrder α] {P : α → α → α → Prop}
    (hsw : ∀ a b c, P a c b → P a b c) (hcyc : ∀ a b c, P b c a → P a b c)
    (hord : ∀ a b c, a ≤ b → b ≤ c → P a b c) (x y z : α) : P x y z := by
  rcases le_total x y with hxy | hyx <;> rcases le_total y z with hyz | hzy
  · exact hord x y z hxy hyz
  · rcases le_total x z with hxz | hzx
    · exact hsw _ _ _ (hord x z y hxz hzy)
    · exact hcyc _ _ _ (hcyc _ _ _ (hord z x y hzx hxy))
  · rcases le_total x z with hxz | hzx
    · exact hcyc _ _ _ (hsw _ _ _ (hord y x z hyx hxz))
    · exact hcyc _ _ _ (hord y z x hyz hzx)
  · exact hcyc _ _ _ (hcyc _ _ _ (hsw _ _ _ (hord z y x hzy hyx)))

private lemma box_mem_pent {box : CBox6} (a0 a1 a2 : ℝ) (y0_hi : OxI.QR) (y0_hi_r : ℝ)
    (h0q : (qrToQ y0_hi : ℝ) = y0_hi_r) (hb : Box6Pent box y0_hi)
    (ha0 : 2 ≤ a0 ∧ a0 ≤ y0_hi_r) (ha1 : 2 ≤ a1 ∧ a1 ≤ 63 / 25) (ha2 : 2 ≤ a2 ∧ a2 ≤ 63 / 25) :
    (tBox box).mem ![a0, a1, a2, 2, 2, 2] := by
  rcases hb with ⟨l0, h0, l1, h1, l2, h2, l3, h3, l4, h4, l5, h5⟩
  exact mem_tBox_of_6_ph (by simpa [l0, h0, qr_val_2_ph, h0q] using ha0)
    (by simpa [l1, h1, qr_val_2_ph, qr_val_252_ph] using ha1)
    (by simpa [l2, h2, qr_val_2_ph, qr_val_252_ph] using ha2)
    (by simp [l3, h3, qr_val_2_ph]) (by simp [l4, h4, qr_val_2_ph]) (by simp [l5, h5, qr_val_2_ph])

theorem ph_6T1_ear_le_hi {y0 y1 y2 d : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (_hd : 301 / 100 ≤ d) (hD : 0 ≤ deltaY y0 y1 y2 d 2 2) :
    d ≤ ear6Hi y1 y2 := by
  have hneg_ord : ∀ a0 a1 a2 : ℝ, (2 ≤ a0 ∧ a0 ≤ 63 / 25) → (2 ≤ a1 ∧ a1 ≤ 63 / 25) →
      (2 ≤ a2 ∧ a2 ≤ 63 / 25) → a1 ≤ a2 → deltaY a0 a1 a2 (ear6Hi a1 a2) 2 2 < 0 := fun a0 a1 a2 ha0
        ha1 ha2 h12 => by
    have hx := box_mem_pent (box := boxPh6T1EarInfeas) a0 a1 a2 ⟨63, 24⟩ (63 / 25) qr_val_252_ph
      (by simp [Box6Pent, boxPh6T1EarInfeas, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
        vec6_5_ph]) ha0 ha1 ha2
    have hsp := lin3DDeltaDirect_spec_ph boxPh6T1EarInfeas (mkQ 7 4) (mkQ 0 1) (mkQ 11 25) (mkQ 2 1)
      (mkQ 0 1) (mkQ 2 1) (mkQ 0 1) (mkQ 0 1) true
    have hres := checkPhTreeDirect_single_sound hsp [(1, 2)] treePh6T1EarInfeas certPh6T1EarInfeas
      ![a0, a1, a2, 2, 2, 2] hx (fun p hp => by
        simp only [List.mem_singleton] at hp
        subst hp
        exact h12)
    simp only [lin3DDeltaTarget, lin3DDeltaVal, lin3Dd3, lin3Dd4, lin3Dd5, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
    norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres
    rw [show (7 / 4 : ℝ) + 11 / 25 * (a1 + a2) = ear6Hi a1 a2 by unfold ear6Hi; ring] at hres;
      linarith
  have hneg : deltaY y0 y1 y2 (ear6Hi y1 y2) 2 2 < 0 := by
    rcases le_total y1 y2 with h12 | h21
    · exact hneg_ord y0 y1 y2 h0 h1 h2 h12
    · rw [show deltaY y0 y1 y2 (ear6Hi y1 y2) 2 2 = deltaY y0 y2 y1 (ear6Hi y2 y1) 2 2 by
      unfold deltaY deltaX ear6Hi
      ring]
      exact hneg_ord y0 y2 y1 h0 h2 h1 h21
  by_contra hgt; push Not at hgt
  linarith [ear56_deltaY_strictAnti h0 h1 h2 (by unfold ear6Hi; linarith : 301 / 100 ≤ ear6Hi y1 y2)
    hgt]

/-! ## 2. Middle-Triangle `deltaY > 0` Bounds & Concavity Helpers -/

private lemma deltaY_pos_of_lo_pos_hi_nonneg_y4 {y0 y1 y2 a t b d5 d6 : ℝ}
    (hy0 : 0 < y0) (ha : 0 ≤ a) (hat : a ≤ t) (htb : t < b)
    (hDa : 0 < deltaY y0 y1 y2 a d5 d6) (hDb : 0 ≤ deltaY y0 y1 y2 b d5 d6) :
    0 < deltaY y0 y1 y2 t d5 d6 := by
  have hxa : a * a ≤ t * t := by nlinarith
  have hxb : t * t < b * b := by nlinarith
  have hid : (b * b - a * a) * deltaX (y0 * y0) (y1 * y1) (y2 * y2) (t * t) (d5 * d5) (d6 * d6) -
      ((b * b - t * t) * deltaX (y0 * y0) (y1 * y1) (y2 * y2) (a * a) (d5 * d5) (d6 * d6) +
        (t * t - a * a) * deltaX (y0 * y0) (y1 * y1) (y2 * y2) (b * b) (d5 * d5) (d6 * d6)) =
      (y0 * y0) * (b * b - a * a) * (t * t - a * a) * (b * b - t * t) := by unfold deltaX; ring
  have hnn : 0 ≤ (y0 * y0) * (b * b - a * a) * (t * t - a * a) * (b * b - t * t) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) (by linarith)
  unfold deltaY at hDa hDb ⊢
  nlinarith [mul_pos (by linarith : 0 < b * b - t * t) hDa, mul_nonneg (by linarith : 0 ≤ t * t - a
    * a) hDb]

private lemma deltaY_pos_of_endpoints_y4 {y0 y1 y2 a t b d5 d6 : ℝ}
    (hy0 : 0 < y0) (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b)
    (hDa : 0 < deltaY y0 y1 y2 a d5 d6) (hDb : 0 < deltaY y0 y1 y2 b d5 d6) :
    0 < deltaY y0 y1 y2 t d5 d6 :=
  (eq_or_lt_of_le htb).elim (fun h => h ▸ hDb) (fun hlt => deltaY_pos_of_lo_pos_hi_nonneg_y4 hy0 ha
    hat hlt hDa hDb.le)

theorem ph_6T1_mid_delta_pos_301 {y0 y1 y2 d5 d6 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd5 : 301 / 100 ≤ d5 ∧ d5 ≤ ear6Hi y0 y2) (hd6 : 301 / 100 ≤ d6 ∧ d6 ≤ ear6Hi y0 y1) :
    0 < deltaY y0 y1 y2 (301 / 100) d5 d6 := by
  have goD : ∀ (box : CBox6) (tree : LpTreeL2Plus) (sym : List (Fin 6 × Fin 6)) (d4_0 d4_1 d5_0 d5_1
    : OxI.QR) (a0 a1 a2 : ℝ),
      Box6Pent box ⟨63, 24⟩ → (2 ≤ a0 ∧ a0 ≤ 63 / 25) → (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63
        / 25) →
      (∀ p ∈ sym, (![a0, a1, a2, (2 : ℝ), 2, 2] : Fin 6 → ℝ) p.1 ≤ (![a0, a1, a2, (2 : ℝ), 2, 2] :
        Fin 6 → ℝ) p.2) →
      checkPhTreeDirect [evPhLin3DDelta (mkQ 301 100) (mkQ 0 1) (mkQ 0 1) d4_0 d4_1 d5_0 d5_1 (mkQ 0
        1) false] sym box tree = true →
      0 < deltaY a0 a1 a2 (301 / 100) ((qrToQ d4_0 : ℝ) + (qrToQ d4_1 : ℝ) * (a0 + a2)) ((qrToQ d5_0
        : ℝ) + (qrToQ d5_1 : ℝ) * (a0 + a1)) :=
    fun box tree sym d4_0 d4_1 d5_0 d5_1 a0 a1 a2 hb ha0 ha1 ha2 hsym hchk => by
      have hsp := lin3DDeltaDirect_spec_ph box (mkQ 301 100) (mkQ 0 1) (mkQ 0 1) d4_0 d4_1 d5_0 d5_1
        (mkQ 0 1) false
      have hres := checkPhTreeDirect_single_sound hsp sym tree hchk _ (box_mem_pent a0 a1 a2 ⟨63,
        24⟩ (63 / 25) qr_val_252_ph hb ha0 ha1 ha2) hsym
      simp only [lin3DDeltaTarget, lin3DDeltaVal, lin3Dd3, lin3Dd4, lin3Dd5, Bool.false_eq_true,
        ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres ⊢; exact hres
  have goSym : ∀ (box : CBox6) (tree : LpTreeL2Plus) (d4_0 d4_1 : OxI.QR), Box6Pent box ⟨63, 24⟩ →
      checkPhTreeDirect [evPhLin3DDelta (mkQ 301 100) (mkQ 0 1) (mkQ 0 1) d4_0 d4_1 d4_0 d4_1 (mkQ 0
        1) false] [(1, 2)] box tree = true →
      0 < deltaY y0 y1 y2 (301 / 100) ((qrToQ d4_0 : ℝ) + (qrToQ d4_1 : ℝ) * (y0 + y2)) ((qrToQ d4_0
        : ℝ) + (qrToQ d4_1 : ℝ) * (y0 + y1)) :=
    fun box tree d4_0 d4_1 hb hchk => by
      rcases le_total y1 y2 with h12 | h21
      · exact goD box tree [(1, 2)] d4_0 d4_1 d4_0 d4_1 y0 y1 y2 hb h0 h1 h2 (fun p hp => by
        simp only [List.mem_singleton] at hp
        subst hp
        exact h12) hchk
      · rw [show deltaY y0 y1 y2 (301 / 100) ((qrToQ d4_0 : ℝ) + (qrToQ d4_1 : ℝ) * (y0 + y2))
        ((qrToQ d4_0 : ℝ) + (qrToQ d4_1 : ℝ) * (y0 + y1)) =
            deltaY y0 y2 y1 (301 / 100) ((qrToQ d4_0 : ℝ) + (qrToQ d4_1 : ℝ) * (y0 + y1)) ((qrToQ
              d4_0 : ℝ) + (qrToQ d4_1 : ℝ) * (y0 + y2)) by unfold deltaY deltaX; ring]
        exact goD box tree [(1, 2)] d4_0 d4_1 d4_0 d4_1 y0 y2 y1 hb h0 h2 h1 (fun p hp => by
          simp only [List.mem_singleton] at hp
          subst hp
          exact h21) hchk
  have hC00 : 0 < deltaY y0 y1 y2 (301 / 100) (301 / 100) (301 / 100) := by
    have h := goSym boxPh6T1DeltaC00 treePh6T1DeltaC00 (mkQ 301 100) (mkQ 0 1)
      (by simp [Box6Pent, boxPh6T1DeltaC00, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
        vec6_5_ph]) certPh6T1DeltaC00
    norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h; exact h
  have hC10_gen : ∀ a0 a1 a2 : ℝ, (2 ≤ a0 ∧ a0 ≤ 63 / 25) → (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤
    63 / 25) →
      0 < deltaY a0 a1 a2 (301 / 100) (ear6Hi a0 a2) (301 / 100) := fun a0 a1 a2 ha0 ha1 ha2 => by
    have h := goD boxPh6T1DeltaC10 treePh6T1DeltaC10 [] (mkQ 7 4) (mkQ 11 25) (mkQ 301 100) (mkQ 0
      1) a0 a1 a2
      (by simp [Box6Pent, boxPh6T1DeltaC10, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
        vec6_5_ph]) ha0 ha1 ha2 (by simp) certPh6T1DeltaC10
    norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h; unfold ear6Hi; exact h
  have hC01 : 0 < deltaY y0 y1 y2 (301 / 100) (301 / 100) (ear6Hi y0 y1) := by
    rw [show deltaY y0 y1 y2 (301 / 100) (301 / 100) (ear6Hi y0 y1) = deltaY y0 y2 y1 (301 / 100)
      (ear6Hi y0 y1) (301 / 100) by unfold deltaY deltaX; ring]
    exact hC10_gen y0 y2 y1 h0 h2 h1
  have hC11 : 0 < deltaY y0 y1 y2 (301 / 100) (ear6Hi y0 y2) (ear6Hi y0 y1) := by
    have h := goSym boxPh6T1DeltaC11 treePh6T1DeltaC11 (mkQ 7 4) (mkQ 11 25)
      (by simp [Box6Pent, boxPh6T1DeltaC11, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
        vec6_5_ph]) certPh6T1DeltaC11
    norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h; unfold ear6Hi; exact h
  have hperm5 : ∀ c e : ℝ, deltaY y1 y2 y0 e c (301 / 100) = deltaY y0 y1 y2 (301 / 100) e c := fun
    _ _ => by unfold deltaY deltaX; ring
  have hD_d5_0 : 0 < deltaY y0 y1 y2 (301 / 100) d5 (301 / 100) := by
    rw [← hperm5]
    exact deltaY_pos_of_endpoints_y4 (by linarith) (by norm_num) hd5.1 hd5.2
      (by rw [hperm5]; exact hC00) (by rw [hperm5]; exact hC10_gen y0 y1 y2 h0 h1 h2)
  have hD_d5_1 : 0 < deltaY y0 y1 y2 (301 / 100) d5 (ear6Hi y0 y1) := by
    rw [← hperm5]
    exact deltaY_pos_of_endpoints_y4 (by linarith) (by norm_num) hd5.1 hd5.2
      (by rw [hperm5]; exact hC01) (by rw [hperm5]; exact hC11)
  have hperm6 : ∀ e : ℝ, deltaY y2 y0 y1 e (301 / 100) d5 = deltaY y0 y1 y2 (301 / 100) d5 e := fun
    e => by unfold deltaY deltaX; ring
  rw [← hperm6 d6]
  exact deltaY_pos_of_endpoints_y4 (by linarith) (by norm_num) hd6.1 hd6.2
    (by rw [hperm6]; exact hD_d5_0) (by rw [hperm6]; exact hD_d5_1)

theorem ph_6T1_mid_delta_pos_of_le_173 {y0 y1 y2 d4 d5 d6 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd4 : 301 / 100 ≤ d4 ∧ d4 ≤ 173 / 100 + (21 / 50) * (y1 + y2))
    (hd5 : 301 / 100 ≤ d5 ∧ d5 ≤ 173 / 100 + (21 / 50) * (y0 + y2))
    (hd6 : 301 / 100 ≤ d6 ∧ d6 ≤ 173 / 100 + (21 / 50) * (y0 + y1)) :
    0 < deltaY y0 y1 y2 d4 d5 d6 := by
  have hcos : ∀ a b d : ℝ, (2 ≤ a ∧ a ≤ 63 / 25) → (2 ≤ b ∧ b ≤ 63 / 25) →
      (301 / 100 ≤ d ∧ d ≤ 173 / 100 + (21 / 50) * (a + b)) → |(a * a + b * b - d * d) / (2 * a *
        b)| ≤ 46 / 100 := fun a b d ha hb hd => by
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    rw [abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    exact ⟨by nlinarith only [hd.2, show d * d ≤ (173 / 100 + (21 / 50) * (a + b)) ^ 2 by nlinarith
      only [hd.1, hd.2, ha.1, hb.1],
      show 0 ≤ (27 / 100 : ℝ) * (a - b) ^ 2 by positivity, show 4 ≤ a + b by linarith only [ha.1,
        hb.1]],
      by nlinarith only [ha.1, ha.2, hb.1, hb.2, show (301 / 100 : ℝ) ^ 2 ≤ d * d by nlinarith only
        [hd.1], show (a - b) ^ 2 ≤ (52 / 100 : ℝ) ^ 2 by nlinarith only [ha.1, ha.2, hb.1, hb.2]]⟩
  set c1 := (y1 * y1 + y2 * y2 - d4 * d4) / (2 * y1 * y2)
  set c2 := (y0 * y0 + y2 * y2 - d5 * d5) / (2 * y0 * y2)
  set c3 := (y0 * y0 + y1 * y1 - d6 * d6) / (2 * y0 * y1)
  have hc1 := hcos y1 y2 d4 h1 h2 hd4; have hc2 := hcos y0 y2 d5 h0 h2 hd5; have hc3 := hcos y0 y1
    d6 h0 h1 hd6
  have hid : deltaY y0 y1 y2 d4 d5 d6 = 4 * (y0 * y1 * y2) ^ 2 * (1 - c1 ^ 2 - c2 ^ 2 - c3 ^ 2 + 2 *
    c1 * c2 * c3) := by
    have : y0 ≠ 0 := by linarith
    have : y1 ≠ 0 := by linarith
    have : y2 ≠ 0 := by linarith
    unfold deltaY deltaX; dsimp only [c1, c2, c3]; field_simp; ring
  have h1sq : c1 ^ 2 ≤ (46 / 100 : ℝ) ^ 2 := by nlinarith only [abs_le.mp hc1]
  have h2sq : c2 ^ 2 ≤ (46 / 100 : ℝ) ^ 2 := by nlinarith only [abs_le.mp hc2]
  have h3sq : c3 ^ 2 ≤ (46 / 100 : ℝ) ^ 2 := by nlinarith only [abs_le.mp hc3]
  have hprod_abs : |c1 * c2 * c3| ≤ (46 / 100 : ℝ) ^ 3 := by
    rw [abs_mul, abs_mul]
    calc |c1| * |c2| * |c3| ≤ (46 / 100) * (46 / 100) * (46 / 100) := by gcongr
      _ = (46 / 100 : ℝ) ^ 3 := by ring
  have hprod : -(46 / 100 : ℝ) ^ 3 ≤ c1 * c2 * c3 := (abs_le.mp hprod_abs).1
  rw [hid]
  have : 0 < y0 := by linarith
  have : 0 < y1 := by linarith
  have : 0 < y2 := by linarith
  exact mul_pos (by positivity) (by linarith)

/-! ## 3. Middle-Triangle `∂taum/∂d4 > 0` & 3-Step Monotonicity (Including `deltaY = 0` Limit) -/

theorem ph_6T1_mid_dy4_pos {y0 y1 y2 d4 d5 d6 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd4 : 301 / 100 ≤ d4 ∧ d4 ≤ ear6Hi y1 y2)
    (hd5 : 301 / 100 ≤ d5 ∧ d5 ≤ 397 / 100)
    (hd6 : 301 / 100 ≤ d6 ∧ d6 ≤ 397 / 100) :
    0 < num1 (rho y0) (rho y1) (rho y2) (xrr y1 y2 d4) (xrr y0 y2 d5) (xrr y0 y1 d6) := by
  suffices hord : ∀ a0 a1 a2 e4 e5 e6 : ℝ,
      (2 ≤ a0 ∧ a0 ≤ 63 / 25) → (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) →
      (301 / 100 ≤ e4 ∧ e4 ≤ ear6Hi a1 a2) →
      (301 / 100 ≤ e5 ∧ e5 ≤ 397 / 100) → (301 / 100 ≤ e6 ∧ e6 ≤ 397 / 100) → a1 ≤ a2 →
      0 < num1 (rho a0) (rho a1) (rho a2) (xrr a1 a2 e4) (xrr a0 a2 e5) (xrr a0 a1 e6) by
    rcases le_total y1 y2 with h12 | h21
    · exact hord y0 y1 y2 d4 d5 d6 h0 h1 h2 hd4 hd5 hd6 h12
    · have hs := hord y0 y2 y1 d4 d6 d5 h0 h2 h1 ⟨hd4.1, by unfold ear6Hi at hd4 ⊢; linarith
      [hd4.2]⟩ hd6 hd5 h21
      have heq : num1 (rho y0) (rho y2) (rho y1) (xrr y2 y1 d4) (xrr y0 y1 d6) (xrr y0 y2 d5) =
          num1 (rho y0) (rho y1) (rho y2) (xrr y1 y2 d4) (xrr y0 y2 d5) (xrr y0 y1 d6) := by
        unfold num1 xrr
        ring
      rwa [heq] at hs
  intro a0 a1 a2 e4 e5 e6 ha0 ha1 ha2 he4 he5 he6 h12
  let x : Fin 6 → ℝ := ![a0, a1, a2, e4, e5, e6]
  have h0q : (qrToQ (mkQ 0 1) : ℝ) = 0 := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have evalDy : ∀ (box : CBox6) (sym : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus) (l1 h1' l2 h2'
    h3' : OxI.QR)
      (a1lo a1hi a2lo a2hi e4hi : ℝ), (box.lo 0 = ⟨2, 0⟩ ∧ box.hi 0 = ⟨63, 24⟩ ∧ box.lo 1 = l1 ∧
        box.hi 1 = h1' ∧
        box.lo 2 = l2 ∧ box.hi 2 = h2' ∧ box.lo 3 = ⟨301, 99⟩ ∧ box.hi 3 = h3' ∧
        box.lo 4 = ⟨301, 99⟩ ∧ box.hi 4 = ⟨397, 99⟩ ∧ box.lo 5 = ⟨301, 99⟩ ∧ box.hi 5 = ⟨397, 99⟩) →
      (a1lo ≤ a1 ∧ a1 ≤ a1hi) → (a2lo ≤ a2 ∧ a2 ≤ a2hi) → e4 ≤ e4hi → (∀ p ∈ sym, x p.1 ≤ x p.2) →
      checkPhTreeDirect [evPhDy4] sym box tree = true → 0 < a1lo → 0 < a2lo →
      (qrToQ l1 : ℝ) = a1lo → (qrToQ h1' : ℝ) = a1hi → (qrToQ l2 : ℝ) = a2lo → (qrToQ h2' : ℝ) =
        a2hi → (qrToQ h3' : ℝ) = e4hi →
      0 < num1 (rho a0) (rho a1) (rho a2) (xrr a1 a2 e4) (xrr a0 a2 e5) (xrr a0 a1 e6) := by
    intro box sym tree l1 h1' l2 h2' h3' a1lo a1hi a2lo a2hi e4hi hb ha1b ha2b he4hi hsym hchk _ _
      hl1 hh1 hl2 hh2 hh3
    rcases hb with ⟨l0, h0', rl1, rh1, rl2, rh2, l3, rh3, l4, h4', l5, h5'⟩
    have hq397 : (qrToQ ⟨(397 : Int), 99⟩ : ℝ) = 397 / 100 := by norm_num [qrToQ,
      Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    have hx : (tBox box).mem x := mem_tBox_of_6_ph (by simpa [l0, h0', qr_val_2_ph, qr_val_252_ph,
      x] using ha0)
      (by simpa [rl1, rh1, hl1, hh1, x] using ha1b) (by simpa [rl2, rh2, hl2, hh2, x] using ha2b)
      (by simpa [l3, rh3, qr_val_301_ph, hh3, x] using ⟨he4.1, he4hi⟩)
      (by simpa [l4, h4', qr_val_301_ph, hq397, x] using he5) (by simpa [l5, h5', qr_val_301_ph,
        hq397, x] using he6)
    have hres := cleanDerivDirect_pos_ph 0 box sym tree hchk x hx hsym
    simpa only [cleanDerivTarget, Bool.false_eq_true, ↓reduceIte, Fin.val_zero, add_zero, x,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hres
  have h113 : (qrToQ ⟨113, 49⟩ : ℝ) = 113 / 50 := by norm_num [qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  by_cases ha2_low : a2 ≤ 113 / 50
  · exact evalDy boxPh6T1Dy4LL [(1, 2)] treePh6T1Dy4LL ⟨2, 0⟩ ⟨113, 49⟩ ⟨2, 0⟩ ⟨113, 49⟩ ⟨187, 49⟩ 2
      (113 / 50) 2 (113 / 50) (187 / 50)
      (by simp [boxPh6T1Dy4LL, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph])
        ⟨ha1.1, le_trans h12 ha2_low⟩ ⟨ha2.1, ha2_low⟩
      (by unfold ear6Hi at he4; linarith [he4.2]) (fun p hp => by
          simp only [List.mem_singleton] at hp
          subst hp
          exact h12) certPh6T1Dy4LL
      (by norm_num) (by norm_num) qr_val_2_ph h113 qr_val_2_ph h113 (by norm_num [qrToQ,
        Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ])
  · push Not at ha2_low
    by_cases ha1_low : a1 ≤ 113 / 50
    · exact evalDy boxPh6T1Dy4LH [] treePh6T1Dy4LH ⟨2, 0⟩ ⟨113, 49⟩ ⟨113, 49⟩ ⟨63, 24⟩ ⟨193, 49⟩ 2
        (113 / 50) (113 / 50) (63 / 25) (193 / 50)
        (by simp [boxPh6T1Dy4LH, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph])
          ⟨ha1.1, ha1_low⟩ ⟨ha2_low.le, ha2.2⟩
        (by unfold ear6Hi at he4; linarith [he4.2]) (by simp) certPh6T1Dy4LH (by norm_num) (by
          norm_num) qr_val_2_ph h113 h113 qr_val_252_ph
        (by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ])
    · push Not at ha1_low
      exact evalDy boxPh6T1Dy4HH [(1, 2)] treePh6T1Dy4HH ⟨113, 49⟩ ⟨63, 24⟩ ⟨113, 49⟩ ⟨63, 24⟩ ⟨397,
        99⟩ (113 / 50) (63 / 25) (113 / 50) (63 / 25) (397 / 100)
        (by simp [boxPh6T1Dy4HH, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph])
          ⟨ha1_low.le, ha1.2⟩ ⟨ha2_low.le, ha2.2⟩
        (by unfold ear6Hi at he4; linarith [he4.2]) (fun p hp => by
          simp only [List.mem_singleton] at hp
          subst hp
          exact h12) certPh6T1Dy4HH
        (by norm_num) (by norm_num) h113 qr_val_252_ph h113 qr_val_252_ph (by norm_num [qrToQ,
          Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ])

private lemma upsX_pos_of_ear6Hi {a b d : ℝ}
    (ha : 2 ≤ a ∧ a ≤ 63 / 25) (hb : 2 ≤ b ∧ b ≤ 63 / 25) (hd : 301 / 100 ≤ d ∧ d ≤ ear6Hi a b) :
    0 < upsX (a * a) (b * b) (d * d) := by
  have hfac : upsX (a * a) (b * b) (d * d) = (a + b + d) * (a + b - d) * (a - b + d) * (b - a + d)
    := by unfold upsX; ring
  rw [hfac]; have h2 : 0 < a + b - d := by unfold ear6Hi at hd; linarith [hd.2]
  have : 0 < a + b + d := by linarith
  have : 0 < a - b + d := by linarith
  have : 0 < b - a + d := by linarith
  positivity

private lemma tendsto_dihY_at_zero_core {N D : ℝ → ℝ} {a q : ℝ}
    (ha : 0 < a) (hD0 : D q = 0) (hu : 0 < (N q) ^ 2)
    (hDpos : ∀ᶠ s in nhdsWithin q (Set.Iio q), 0 < D s) (hcD : Continuous D) (hcN : Continuous N) :
    Filter.Tendsto (fun s => Real.pi / 2 + atn2 (Real.sqrt (4 * (a * a) * D s)) (-(N s)))
      (nhdsWithin q (Set.Iio q)) (nhds (Real.pi / 2 + atn2 (Real.sqrt (4 * (a * a) * D q)) (-(N
        q)))) := by
  have hN_ne : N q ≠ 0 := fun h => by rw [h] at hu; norm_num at hu
  let D4 := fun s => 4 * (a * a) * D s
  have hD4pos : ∀ᶠ s in nhdsWithin q (Set.Iio q), 0 < D4 s := by
    filter_upwards [hDpos] with s hs
    positivity
  have hNt : Filter.Tendsto (fun s => -(N s)) (nhdsWithin q (Set.Iio q)) (nhds (-(N q))) :=
    (hcN.neg.continuousAt (x := q)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio q))
  have hDt : Filter.Tendsto (fun s => Real.sqrt (D4 s)) (nhdsWithin q (Set.Iio q)) (nhdsWithin 0
    (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
      have ht : Filter.Tendsto (fun s => Real.sqrt (D4 s)) (nhdsWithin q (Set.Iio q)) (nhds
        (Real.sqrt (D4 q))) :=
        (((continuous_const.mul hcD).sqrt).continuousAt (x := q)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Iio q))
      rwa [show D4 q = 0 by dsimp only [D4]; rw [hD0, mul_zero], Real.sqrt_zero] at ht) (by
        filter_upwards [hD4pos] with s hs; exact Real.sqrt_pos.mpr hs)
  have hcongr : ∀ {L : ℝ}, Filter.Tendsto (fun s => Real.pi / 2 + Real.arctan (-(N s) * (Real.sqrt
    (D4 s))⁻¹))
      (nhdsWithin q (Set.Iio q)) (nhds L) →
      Filter.Tendsto (fun s => Real.pi / 2 + atn2 (Real.sqrt (D4 s)) (-(N s))) (nhdsWithin q
        (Set.Iio q)) (nhds L) := fun h =>
    h.congr' (by
      filter_upwards [hD4pos] with s hs
      rw [← div_eq_mul_inv]
      exact congrArg (Real.pi / 2 + ·) (atn2_eq_arctan (Real.sqrt_pos.mpr hs)).symm)
  have hatn0 : atn2 0 (-(N q)) = if 0 < -(N q) then Real.pi / 2 else -(Real.pi / 2) := by
    unfold atn2; have h1 : ¬ |-(N q)| < (0 : ℝ) := not_lt.mpr (abs_nonneg _)
    by_cases hp : 0 < -(N q)
    · simp only [h1, hp, ↓reduceIte, zero_div, Real.arctan_zero, sub_zero]
    · simp only [h1, hp, lt_of_le_of_ne (not_lt.mp hp) (neg_ne_zero.mpr hN_ne), ↓reduceIte,
      zero_div, Real.arctan_zero, sub_zero]
  rw [show 4 * (a * a) * D q = 0 by rw [hD0, mul_zero], Real.sqrt_zero, hatn0]
  rcases lt_or_gt_of_ne (neg_ne_zero.mpr hN_ne) with hn | hp
  · simp only [not_lt.mpr hn.le, ↓reduceIte, add_neg_cancel]
    exact hcongr (by simpa [show Real.pi / 2 + -(Real.pi / 2) = 0 by ring] using
      (tendsto_const_nhds (x := Real.pi / 2)).add ((Real.tendsto_arctan_atBot.mono_right
        nhdsWithin_le_nhds).comp (Filter.Tendsto.neg_mul_atTop hn hNt (tendsto_inv_nhdsGT_zero.comp
        hDt))))
  · simp only [hp, ↓reduceIte]
    exact hcongr (by simpa [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] using
      (tendsto_const_nhds (x := Real.pi / 2)).add ((Real.tendsto_arctan_atTop.mono_right
        nhdsWithin_le_nhds).comp (Filter.Tendsto.pos_mul_atTop hp hNt (tendsto_inv_nhdsGT_zero.comp
        hDt))))

private lemma tendsto_dihY_at_deltaY_zero_slot6 {a b c d5 d6 q : ℝ} (ha : 0 < a) (hD0 : deltaY a b c
  d5 d6 q = 0)
    (hDpos : ∀ᶠ s in nhdsWithin q (Set.Iio q), 0 < deltaY a b c d5 d6 s) (hu1 : 0 < upsX (a * a) (b
      * b) (q * q)) (hu2 : 0 < upsX (a * a) (c * c) (d6 * d6)) :
    Filter.Tendsto (fun s => dihY a b c d5 d6 s) (nhdsWithin q (Set.Iio q)) (nhds (dihY a b c d5 d6
      q)) := by
  have hid := four_x1_deltaX_add_deltaX4_sq (a * a) (b * b) (c * c) (d5 * d5) (d6 * d6) (q * q)
  rw [show deltaX (a * a) (b * b) (c * c) (d5 * d5) (d6 * d6) (q * q) = 0 from hD0, mul_zero,
    zero_add] at hid
  exact tendsto_dihY_at_zero_core (N := fun s => deltaX4 (a * a) (b * b) (c * c) (d5 * d5) (d6 * d6)
    (s * s))
    (D := fun s => deltaY a b c d5 d6 s) ha hD0 (by nlinarith [mul_pos hu1 hu2]) hDpos (by
      unfold deltaY deltaX
      fun_prop) (by unfold deltaX4; fun_prop)

private lemma tendsto_dihY_at_deltaY_zero_slot4 {a b c d5 d6 q : ℝ} (ha : 0 < a) (hD0 : deltaY a b c
  q d5 d6 = 0)
    (hDpos : ∀ᶠ s in nhdsWithin q (Set.Iio q), 0 < deltaY a b c s d5 d6) (hu1 : 0 < upsX (a * a) (b
      * b) (d6 * d6)) (hu2 : 0 < upsX (a * a) (c * c) (d5 * d5)) :
    Filter.Tendsto (fun s => dihY a b c s d5 d6) (nhdsWithin q (Set.Iio q)) (nhds (dihY a b c q d5
      d6)) := by
  have hid := four_x1_deltaX_add_deltaX4_sq (a * a) (b * b) (c * c) (q * q) (d5 * d5) (d6 * d6)
  rw [show deltaX (a * a) (b * b) (c * c) (q * q) (d5 * d5) (d6 * d6) = 0 from hD0, mul_zero,
    zero_add] at hid
  exact tendsto_dihY_at_zero_core (N := fun s => deltaX4 (a * a) (b * b) (c * c) (s * s) (d5 * d5)
    (d6 * d6))
    (D := fun s => deltaY a b c s d5 d6) ha hD0 (by nlinarith [mul_pos hu1 hu2]) hDpos (by
      unfold deltaY deltaX
      fun_prop) (by unfold deltaX4; fun_prop)

theorem ph_6T1_mid_collapse_y4 {y0 y1 y2 d4_lo d4 d5 d6 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd4_lo : 301 / 100 ≤ d4_lo) (hd4_le : d4_lo ≤ d4) (hd4_hi : d4 ≤ ear6Hi y1 y2)
    (hd5 : 301 / 100 ≤ d5 ∧ d5 ≤ ear6Hi y0 y2) (hd6 : 301 / 100 ≤ d6 ∧ d6 ≤ ear6Hi y0 y1)
    (hD : 0 ≤ deltaY y0 y1 y2 d4 d5 d6) :
    taum y0 y1 y2 d4_lo d5 d6 ≤ taum y0 y1 y2 d4 d5 d6 ∧ 0 ≤ deltaY y0 y1 y2 d4_lo d5 d6 := by
  rcases eq_or_lt_of_le hd4_le with rfl | hlt
  · exact ⟨le_rfl, hD⟩
  · have hD301 : 0 < deltaY y0 y1 y2 (301 / 100) d5 d6 := ph_6T1_mid_delta_pos_301 h0 h1 h2 hd5 hd6
    have hD_open : ∀ t, d4_lo ≤ t → t < d4 → 0 < deltaY y0 y1 y2 t d5 d6 := fun t ht1 ht2 =>
      deltaY_pos_of_lo_pos_hi_nonneg_y4 (by linarith) (by norm_num) (le_trans hd4_lo ht1) ht2 hD301
        hD
    have hD_lo : 0 ≤ deltaY y0 y1 y2 d4_lo d5 d6 := (hD_open d4_lo le_rfl hlt).le
    have hd5_397 : 301 / 100 ≤ d5 ∧ d5 ≤ 397 / 100 := ⟨hd5.1, by unfold ear6Hi at hd5; linarith
      [hd5.2]⟩
    have hd6_397 : 301 / 100 ≤ d6 ∧ d6 ≤ 397 / 100 := ⟨hd6.1, by unfold ear6Hi at hd6; linarith
      [hd6.2]⟩
    have hstep_lt : ∀ s, d4_lo ≤ s → s < d4 → taum y0 y1 y2 d4_lo d5 d6 ≤ taum y0 y1 y2 s d5 d6 :=
      fun s hs1 hs2 =>
      taum_mono_y4_5 y0 y1 y2 d4_lo s d5 d6 (by linarith) (by linarith) (by linarith) (by linarith)
        hs1
        (fun t ht => hD_open t ht.1 (lt_of_le_of_lt ht.2 hs2))
        (fun t ht => upsX_pos_of_ear6Hi h1 h2 ⟨le_trans hd4_lo ht.1, le_trans ht.2 (le_trans hs2.le
          hd4_hi)⟩)
        (fun t ht => ph_6T1_mid_dy4_pos h0 h1 h2 ⟨le_trans hd4_lo ht.1, le_trans ht.2 (le_trans
          hs2.le hd4_hi)⟩ hd5_397 hd6_397)
    rcases eq_or_lt_of_le hD with hD0 | hDpos
    · have hD0' : deltaY y0 y1 y2 d4 d5 d6 = 0 := hD0.symm
      have hev : ∀ᶠ s in nhdsWithin d4 (Set.Iio d4), d4_lo < s ∧ s < d4 := by
        filter_upwards [Ioo_mem_nhdsLT hlt] with s hs; exact hs
      have hDpos_ev : ∀ᶠ s in nhdsWithin d4 (Set.Iio d4), 0 < deltaY y0 y1 y2 s d5 d6 := by
        filter_upwards [hev] with s hs; exact hD_open s hs.1.le hs.2
      have h1_t := tendsto_dihY_at_deltaY_zero_slot4 (by linarith) hD0' hDpos_ev
        (upsX_pos_of_ear6Hi h0 h1 hd6) (upsX_pos_of_ear6Hi h0 h2 hd5)
      have h2_t : Filter.Tendsto (fun s => dihY y1 y2 y0 d5 d6 s) (nhdsWithin d4 (Set.Iio d4)) (nhds
        (dihY y1 y2 y0 d5 d6 d4)) := by
        have hΔeq (s : ℝ) : deltaY y1 y2 y0 d5 d6 s = deltaY y0 y1 y2 s d5 d6 := by
          unfold deltaY deltaX
          ring
        have hu2 := upsX_pos_of_ear6Hi h1 h0 ⟨hd6.1, by unfold ear6Hi at hd6 ⊢; linarith [hd6.2]⟩
        exact tendsto_dihY_at_deltaY_zero_slot6 (by linarith) (by rw [hΔeq, hD0'])
          (by filter_upwards [hDpos_ev] with s hs; rwa [hΔeq])
          (upsX_pos_of_ear6Hi h1 h2 ⟨le_trans hd4_lo hlt.le, hd4_hi⟩)
          (by unfold upsX at hu2 ⊢; linarith)
      have h3_t : Filter.Tendsto (fun s => dihY y2 y0 y1 d6 s d5) (nhdsWithin d4 (Set.Iio d4)) (nhds
        (dihY y2 y0 y1 d6 d4 d5)) := by
        have hsw : ∀ s, dihY y2 y0 y1 d6 s d5 = dihY y2 y1 y0 d6 d5 s := fun s => dihY_swap23_5 _ _
          _ _ _ _
        simp_rw [hsw]
        have hΔeq (s : ℝ) : deltaY y2 y1 y0 d6 d5 s = deltaY y0 y1 y2 s d5 d6 := by
          unfold deltaY deltaX
          ring
        exact tendsto_dihY_at_deltaY_zero_slot6 (by linarith) (by rw [hΔeq, hD0'])
          (by filter_upwards [hDpos_ev] with s hs; rwa [hΔeq])
          (upsX_pos_of_ear6Hi h2 h1
            ⟨le_trans hd4_lo hlt.le, by unfold ear6Hi at hd4_hi ⊢; linarith⟩)
          (upsX_pos_of_ear6Hi h2 h0 ⟨hd5.1, by unfold ear6Hi at hd5 ⊢; linarith [hd5.2]⟩)
      have htau_t : Filter.Tendsto (fun s => taum y0 y1 y2 s d5 d6) (nhdsWithin d4 (Set.Iio d4))
        (nhds (taum y0 y1 y2 d4 d5 d6)) := by
        simp_rw [taum_eq_rho_dihY]
        exact (((tendsto_const_nhds.mul h1_t).add (tendsto_const_nhds.mul h2_t)).add
          (tendsto_const_nhds.mul h3_t)).sub tendsto_const_nhds
      refine ⟨ge_of_tendsto htau_t ?_, hD_lo⟩
      filter_upwards [hev] with s hs
      exact hstep_lt s hs.1.le hs.2
    · refine ⟨taum_mono_y4_5 y0 y1 y2 d4_lo d4 d5 d6 (by linarith) (by linarith)
        (by linarith) (by linarith) hd4_le ?_
        (fun t ht => upsX_pos_of_ear6Hi h1 h2 ⟨le_trans hd4_lo ht.1, le_trans ht.2 hd4_hi⟩)
        (fun t ht => ph_6T1_mid_dy4_pos h0 h1 h2 ⟨le_trans hd4_lo ht.1, le_trans ht.2 hd4_hi⟩
          hd5_397 hd6_397), hD_lo⟩
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt'
      · exact hDpos
      · exact hD_open t ht.1 hlt'


theorem ph_6T1_mid_collapse3 {y0 y1 y2 d4_lo d4 d5_lo d5 d6_lo d6 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd4 : 301 / 100 ≤ d4_lo ∧ d4_lo ≤ d4 ∧ d4 ≤ ear6Hi y1 y2)
    (hd5 : 301 / 100 ≤ d5_lo ∧ d5_lo ≤ d5 ∧ d5 ≤ ear6Hi y0 y2)
    (hd6 : 301 / 100 ≤ d6_lo ∧ d6_lo ≤ d6 ∧ d6 ≤ ear6Hi y0 y1)
    (hD : 0 ≤ deltaY y0 y1 y2 d4 d5 d6) :
    taum y0 y1 y2 d4_lo d5_lo d6_lo ≤ taum y0 y1 y2 d4 d5 d6 := by
  have ⟨hs1, hD1⟩ := ph_6T1_mid_collapse_y4 h0 h1 h2 hd4.1 hd4.2.1 hd4.2.2 ⟨le_trans hd5.1 hd5.2.1,
    hd5.2.2⟩ ⟨le_trans hd6.1 hd6.2.1, hd6.2.2⟩ hD
  have hD1' : 0 ≤ deltaY y1 y2 y0 d5 d6 d4_lo := by rw [show deltaY y1 y2 y0 d5 d6 d4_lo = deltaY y0
    y1 y2 d4_lo d5 d6 by unfold deltaY deltaX; ring]; exact hD1
  have ⟨hs2, hD2⟩ := ph_6T1_mid_collapse_y4 h1 h2 h0 hd5.1 hd5.2.1
    (by unfold ear6Hi at hd5 ⊢; linarith [hd5.2.2])
    ⟨le_trans hd6.1 hd6.2.1, by unfold ear6Hi at hd6 ⊢; linarith [hd6.2.2]⟩ ⟨hd4.1, le_trans hd4.2.1
      hd4.2.2⟩ hD1'
  rw [taum_cyc_5 y0 y1 y2 d4_lo d5_lo d6, taum_cyc_5 y0 y1 y2 d4_lo d5 d6] at hs2
  have hD2' : 0 ≤ deltaY y2 y0 y1 d6 d4_lo d5_lo := by rw [show deltaY y2 y0 y1 d6 d4_lo d5_lo =
    deltaY y1 y2 y0 d5_lo d6 d4_lo by unfold deltaY deltaX; ring]; exact hD2
  have ⟨hs3, _⟩ := ph_6T1_mid_collapse_y4 h2 h0 h1 hd6.1 hd6.2.1 hd6.2.2
    ⟨hd4.1, by unfold ear6Hi at hd4 ⊢; linarith [hd4.2.1, hd4.2.2]⟩
    ⟨hd5.1, by unfold ear6Hi at hd5 ⊢; linarith [hd5.2.1, hd5.2.2]⟩ hD2'
  rw [taum_cyc_5 y1 y2 y0 d5_lo d6_lo d4_lo, taum_cyc_5 y0 y1 y2 d4_lo d5_lo d6_lo,
    taum_cyc_5 y1 y2 y0 d5_lo d6 d4_lo, taum_cyc_5 y0 y1 y2 d4_lo d5_lo d6] at hs3
  linarith

/-! ## 4. 5-Bucket Ear Lower Bounds (`ph_6T1_ear_bucket`) -/

/-- Lower bound on the diagonal in the indexed back-edge case of the hexagon estimate. -/
noncomputable def bk6Lo (b : Fin 5) (a c : ℝ) : ℝ :=
  match b with
  | 0 => 301 / 100
  | 1 => 71 / 50 + 21 / 50 * (a + c)
  | 2 => 77 / 50 + 21 / 50 * (a + c)
  | 3 => 33 / 20 + 21 / 50 * (a + c)
  | 4 => 173 / 100 + 21 / 50 * (a + c)

/-- Lower score bound in the indexed back-edge case of the hexagon estimate. -/
noncomputable def bk6Lb (b : Fin 5) : ℝ :=
  match b with | 0 => 1 / 25 | 1 => -(7 / 40) | 2 => -(69 / 200) | 3 => -(59 / 125) | 4 => -(69 /
    125)

private lemma bk6Lo_comm (b : Fin 5) (a c : ℝ) : bk6Lo b c a = bk6Lo b a c := by
  rcases b with ⟨b, hb⟩; interval_cases b <;> dsimp [bk6Lo] <;> ring

private lemma bk6Lo_bounds (b : Fin 5) {a c : ℝ} (ha : 2 ≤ a ∧ a ≤ 63 / 25) (hc : 2 ≤ c ∧ c ≤ 63 /
  25) :
    301 / 100 ≤ bk6Lo b a c ∧ bk6Lo b a c ≤ 173 / 100 + (21 / 50) * (a + c) := by
  rcases b with ⟨b, hb⟩; interval_cases b <;> (dsimp only [bk6Lo]; constructor <;> linarith)

private lemma box_pos3_mem {b : CBox6}
    (h0 : 0 < (qrToQ (b.lo 0) : ℝ)) (h1 : 0 < (qrToQ (b.lo 1) : ℝ)) (h2 : 0 < (qrToQ (b.lo 2) : ℝ))
      :
    ∀ z, (tBox b).mem z → ∀ i : Fin 3, 0 < z ⟨i.val, by omega⟩ := fun z hz i => by
  rcases i with ⟨i, hi⟩; interval_cases i
  · exact lt_of_lt_of_le h0 (mem_tBox_coord_ph hz 0).1
  · exact lt_of_lt_of_le h1 (mem_tBox_coord_ph hz 1).1
  · exact lt_of_lt_of_le h2 (mem_tBox_coord_ph hz 2).1

private lemma sq_sub2_bounds {y : ℝ} (hy : 2 ≤ y ∧ y ≤ 63 / 25) :
    0 ≤ y - 2 ∧ y - 2 ≤ 13 / 25 ∧ (y - 2) ^ 2 ≤ (13 / 25) ^ 2 ∧
    (y - 2) ^ 3 ≤ (13 / 25) ^ 2 * (y - 2) ∧ (y - 2) ^ 4 ≤ (13 / 25) ^ 2 * (y - 2) ^ 2 := by
  set t : ℝ := y - 2
  have h1 : 0 ≤ t := by linarith
  have h2 : t ≤ 13 / 25 := by linarith
  have hq : 0 ≤ t * (13 / 25 - t) := by nlinarith only [h1, h2]
  exact ⟨h1, h2, by nlinarith only [h1, h2, hq], by nlinarith only [h1, h2, hq], by nlinarith only
    [h1, h2, hq]⟩

private lemma ear6_cert_eval {box : CBox6} {tree : LpTreeL2Plus}
    (d3_0 s3_1 c0 : OxI.QR) {a0 a1 a2 : ℝ} (h12 : a1 ≤ a2)
    (hx : (tBox box).mem ![a0, a1, a2, 2, 2, 2])
    (hposb : ∀ z, (tBox box).mem z → ∀ i : Fin 3, 0 < z ⟨i.val, by omega⟩)
    (hbd : ∀ z, (tBox box).mem z → (2 ≤ z 0 ∧ z 0 ≤ 63 / 25) ∧ (2 ≤ z 1 ∧ z 1 ≤ 63 / 25) ∧ (2 ≤ z 2
      ∧ z 2 ≤ 63 / 25))
    (ha : (mkSBox56 box).a.a3 = false ∧ (mkSBox56 box).a.a4 = false ∧ (mkSBox56 box).a.a5 = false)
    (hd_bd : ∀ z, (tBox box).mem z → 301 / 100 ≤ lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ (mkQ 0 1) : ℝ)
      (qrToQ s3_1 : ℝ) z ∧
      lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ (mkQ 0 1) : ℝ) (qrToQ s3_1 : ℝ) z < 4)
    (hD : 0 < deltaY a0 a1 a2 ((qrToQ d3_0 : ℝ) + (qrToQ s3_1 : ℝ) * (a1 + a2)) 2 2)
    (hchk : checkPhTree3 [evPh3EarSolQR d3_0 (mkQ 0 1) s3_1 c0 (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0
      1)] [(1, 2)] box tree = true) :
    -(qrToQ c0 : ℝ) ≤ taum a0 a1 a2 ((qrToQ d3_0 : ℝ) + (qrToQ s3_1 : ℝ) * (a1 + a2)) 2 2 := by
  have hsp := evPh3EarSolQR_spec d3_0 (mkQ 0 1) s3_1 c0 (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) box
    ha hposb
    (fun z hz => by linarith [(hd_bd z hz).1])
    (fun z hz => by obtain ⟨z0, z1, _⟩ := hbd z hz; rw [show (4 : ℝ) = 2 * 2 by norm_num]; exact
      upsX_pos_of_pent_face z0 z1 (by norm_num : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 3237 / 1000))
    (fun z hz => by
      obtain ⟨_, z1, z2⟩ := hbd z hz; have hd := hd_bd z hz
      rw [show upsX (z 1 * z 1) (z 2 * z 2) (lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ (mkQ 0 1) : ℝ) (qrToQ
        s3_1 : ℝ) z ^ 2) =
        (z 1 + z 2 + lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ (mkQ 0 1) : ℝ) (qrToQ s3_1 : ℝ) z) *
        (z 1 + z 2 - lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ (mkQ 0 1) : ℝ) (qrToQ s3_1 : ℝ) z) *
        (z 1 - z 2 + lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ (mkQ 0 1) : ℝ) (qrToQ s3_1 : ℝ) z) *
        (z 2 - z 1 + lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ (mkQ 0 1) : ℝ) (qrToQ s3_1 : ℝ) z) by
          unfold upsX
          ring]
      exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith))
    (fun z hz => by obtain ⟨z0, _, z2⟩ := hbd z hz; rw [show (4 : ℝ) = 2 * 2 by norm_num]; exact
      upsX_pos_of_pent_face z0 z2 (by norm_num : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 3237 / 1000))
    (fun z hz => by obtain ⟨z0, z1, z2⟩ := hbd z hz; have hd := hd_bd z hz; exact
      fj_twoEulerAY_pos_of_ear_d_le_4 z0 z1 z2 ⟨by linarith, hd.2.le⟩)
  have hres := checkPhTree3_single_sound ha hsp [(1, 2)] tree hchk ![a0, a1, a2, 2, 2, 2] hx
    (fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      exact h12)
  simp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hres
  have h0 : (qrToQ (mkQ 0 1) : ℝ) = 0 := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  simp only [h0, zero_mul, add_zero, hD, ↓reduceIte] at hres; linarith

theorem ph_6T1_ear_bucket {y0 y1 y2 d : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd : 301 / 100 ≤ d) (hD : 0 ≤ deltaY y0 y1 y2 d 2 2) :
    ∃ b : Fin 5, bk6Lo b y1 y2 ≤ d ∧ bk6Lb b ≤ taum y0 y1 y2 d 2 2 := by
  suffices hord : ∀ a0 a1 a2 e : ℝ,
      (2 ≤ a0 ∧ a0 ≤ 63 / 25) → (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) →
      301 / 100 ≤ e → 0 ≤ deltaY a0 a1 a2 e 2 2 → a1 ≤ a2 →
      ∃ b : Fin 5, bk6Lo b a1 a2 ≤ e ∧ bk6Lb b ≤ taum a0 a1 a2 e 2 2 by
    rcases le_total y1 y2 with h12 | h21
    · exact hord y0 y1 y2 d h0 h1 h2 hd hD h12
    · rw [show deltaY y0 y1 y2 d 2 2 = deltaY y0 y2 y1 d 2 2 by unfold deltaY deltaX; ring] at hD
      obtain ⟨b, hlo, hlb⟩ := hord y0 y2 y1 d h0 h2 h1 hd hD h21
      rw [bk6Lo_comm] at hlo; rw [taum_swap23_5] at hlb; exact ⟨b, hlo, hlb⟩
  intro a0 a1 a2 e ha0 ha1 ha2 he hD h12
  have hs1 : 0 ≤ (a1 - 2) * (63 / 25 - a1) := by nlinarith only [ha1.1, ha1.2]
  have hs2 : 0 ≤ (a2 - 2) * (63 / 25 - a2) := by nlinarith only [ha2.1, ha2.2]
  have hdiff : 0 ≤ (a1 - a2) ^ 2 := sq_nonneg _
  set dB0 := (71 / 50 : ℝ) + (21 / 50) * (a1 + a2)
  set dB1 := (77 / 50 : ℝ) + (21 / 50) * (a1 + a2)
  set dB2 := (33 / 20 : ℝ) + (21 / 50) * (a1 + a2)
  set dB3 := (173 / 100 : ℝ) + (21 / 50) * (a1 + a2)
  have hdB0_lo : 301 / 100 ≤ dB0 := by dsimp only [dB0]; linarith
  have hDB0 : 0 < deltaY a0 a1 a2 dB0 2 2 := by
    refine ear_deltaY_pos_of_secant (y0_hi := 63 / 25) (f0 := 782 / 100) (b := 273 / 100)
      ⟨ha0.1, ha0.2, le_rfl⟩ ha1 ha2 hdB0_lo (by dsimp only [dB0]; linarith) (by norm_num) (by
        norm_num) (fun y hy => upsX_secant_252 hy) ?_
    dsimp only [dB0]; unfold deltaX4; nlinarith only [hs1, hs2, hdiff, ha1, ha2, h12]
  have evalBox : ∀ (box : CBox6) (tree : LpTreeL2Plus) (y0_hi d3_0 s3_1 c0_qr : OxI.QR) (y0_hi_r :
    ℝ),
      Box6Pent box y0_hi → (qrToQ y0_hi : ℝ) = y0_hi_r → y0_hi_r ≤ 63 / 25 → a0 ≤ y0_hi_r →
      (∀ z, (tBox box).mem z → 301 / 100 ≤ lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ (mkQ 0 1) : ℝ) (qrToQ
        s3_1 : ℝ) z ∧
        lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ (mkQ 0 1) : ℝ) (qrToQ s3_1 : ℝ) z < 4) →
      0 < deltaY a0 a1 a2 ((qrToQ d3_0 : ℝ) + (qrToQ s3_1 : ℝ) * (a1 + a2)) 2 2 →
      checkPhTree3 [evPh3EarSolQR d3_0 (mkQ 0 1) s3_1 c0_qr (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1)]
        [(1, 2)] box tree = true →
      -(qrToQ c0_qr : ℝ) ≤ taum a0 a1 a2 ((qrToQ d3_0 : ℝ) + (qrToQ s3_1 : ℝ) * (a1 + a2)) 2 2 :=
        fun box tree y0_hi d3_0 s3_1 c0_qr y0_hi_r hb hy0q hy0_cap hy0_le hd_bd hDc hchk =>
    ear6_cert_eval d3_0 s3_1 c0_qr h12 (box_mem_pent a0 a1 a2 y0_hi y0_hi_r hy0q hb ⟨ha0.1, hy0_le⟩
      ha1 ha2)
      (box_pos3_mem (by simp [hb.1, qr_val_2_ph]) (by simp [hb.2.2.1, qr_val_2_ph]) (by simp
        [hb.2.2.2.2.1, qr_val_2_ph]))
      (fun z hz => by
        rcases hb with ⟨l0, h0', l1, h1', l2, h2', _⟩
        have c0 := mem_tBox_coord_ph hz 0; have c1 := mem_tBox_coord_ph hz 1; have c2 :=
          mem_tBox_coord_ph hz 2
        rw [l0, h0', qr_val_2_ph, hy0q] at c0; rw [l1, h1', qr_val_2_ph, qr_val_252_ph] at c1; rw
          [l2, h2', qr_val_2_ph, qr_val_252_ph] at c2
        exact ⟨⟨c0.1, le_trans c0.2 hy0_cap⟩, c1, c2⟩)
      (by rcases hb with ⟨_, _, _, _, _, _, l3, h3', l4, h4', l5, h5'⟩; simp [mkSBox56, mkSBox56K,
        l3, h3', l4, h4', l5, h5', Kepler.Nli.Engines.OxCompact.qrRad, packQRUpNat56K]; rfl)
      hd_bd hDc hchk
  have hB0_bd : (1 / 25 : ℝ) ≤ taum a0 a1 a2 dB0 2 2 := by
    have hc := evalBox boxPh6T1EarB0 treePh6T1EarB0 ⟨63, 24⟩ (mkQ 71 50) (mkQ 21 50) (mkQ (-1) 25)
      (63 / 25)
      (by simp [Box6Pent, boxPh6T1EarB0, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
        vec6_5_ph]) qr_val_252_ph le_rfl ha0.2
      (fun z hz => by
        have c1 := mem_tBox_coord_ph hz 1; have c2 := mem_tBox_coord_ph hz 2
        simp only [boxPh6T1EarB0, vec6_1_ph, vec6_2_ph, qr_val_2_ph, qr_val_252_ph] at c1 c2
        dsimp only [lin3Dd3]; norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ];
          constructor <;> linarith)
      (by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]; exact hDB0) certPh6T1EarB0
    norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hc; exact hc
  by_cases hc0 : e ≤ dB0
  · have h301_bd : (1 / 25 : ℝ) ≤ taum a0 a1 a2 (301 / 100) 2 2 := by
      have hc := evalBox boxPh6T1EarD301 treePh6T1EarD301 ⟨63, 24⟩ (mkQ 301 100) (mkQ 0 1) (mkQ (-1)
        25) (63 / 25)
        (by simp [Box6Pent, boxPh6T1EarD301, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
          vec6_5_ph]) qr_val_252_ph le_rfl ha0.2
        (fun _ _ => by simp only [lin3Dd3]; norm_num [mkQ, qrToQ,
          Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ])
        (by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]; exact
          ear_deltaY_pos_of_le_308 ha0 ha1 ha2 le_rfl (by linarith)) certPh6T1EarD301
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hc; exact hc
    have hq := taum_ear_quasiconcave_Icc ha0 ha1 ha2 (le_refl 0) le_rfl he hc0 hDB0
    simp only [zero_mul, add_zero] at hq; exact ⟨0, he, le_trans (le_min h301_bd hB0_bd) hq⟩
  · push Not at hc0
    have mkBucketSec : ∀ (d_cur y0_hi lb_val f0 b_sec : ℝ) (y0_hi_qr d3_0 c0_qr : OxI.QR) (box :
      CBox6) (tree : LpTreeL2Plus),
        Box6Pent box y0_hi_qr → dB0 ≤ d_cur → e ≤ d_cur → d_cur ≤ 173 / 100 + (21 / 50) * (a1 + a2)
          → lb_val ≤ (5513 / 5200 : ℝ) * (y0_hi - 63 / 25) →
        -(deltaX4 (y0_hi * y0_hi) (a1 * a1) (a2 * a2) (d_cur * d_cur) 4 4) < (f0 + b_sec * (a1 - 2))
          * (f0 + b_sec * (a2 - 2)) →
        (∀ y : ℝ, 2 ≤ y ∧ y ≤ 63 / 25 → (f0 + b_sec * (y - 2)) ^ 2 ≤ upsX (y0_hi * y0_hi) (y * y) 4)
          →
        (qrToQ y0_hi_qr : ℝ) = y0_hi → (qrToQ d3_0 : ℝ) + (qrToQ (mkQ 21 50) : ℝ) * (a1 + a2) =
          d_cur → -(qrToQ c0_qr : ℝ) = lb_val →
        301 / 100 ≤ (qrToQ d3_0 : ℝ) + (21 / 50 : ℝ) * 4 → (qrToQ d3_0 : ℝ) + (21 / 50 : ℝ) * (126 /
          25) < 4 →
        checkPhTree3 [evPh3EarSolQR d3_0 (mkQ 0 1) (mkQ 21 50) c0_qr (mkQ 0 1) (mkQ 0 1) (mkQ 0 1)
          (mkQ 0 1)] [(1, 2)] box tree = true →
        (2 ≤ y0_hi ∧ y0_hi ≤ 63 / 25) → 0 ≤ f0 → 0 ≤ b_sec →
        lb_val ≤ taum a0 a1 a2 e 2 2 := fun d_cur y0_hi lb_val f0 b_sec y0_hi_qr d3_0 c0_qr box tree
          hb hlo_cur hle_cur hhi_cur hflat hgap hsec hyq hd_eq hc_eq hd_lo_k hd_hi_k hchk hy0_bd hf0
          hb_sec => by
      by_cases hy0 : a0 ≤ y0_hi
      · have hDc : 0 < deltaY a0 a1 a2 d_cur 2 2 :=
          ear_deltaY_pos_of_secant ⟨ha0.1, hy0, hy0_bd.2⟩ ha1 ha2 (by linarith) hhi_cur hf0 hb_sec
            hsec hgap
        have hc := evalBox box tree y0_hi_qr d3_0 (mkQ 21 50) c0_qr y0_hi hb hyq hy0_bd.2 hy0
          (fun z hz => by
            have c1 := mem_tBox_coord_ph hz 1; have c2 := mem_tBox_coord_ph hz 2
            rw [hb.2.2.1, hb.2.2.2.1, qr_val_2_ph, qr_val_252_ph] at c1; rw [hb.2.2.2.2.1,
              hb.2.2.2.2.2.1, qr_val_2_ph, qr_val_252_ph] at c2
            dsimp only [lin3Dd3]
            norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hd_lo_k hd_hi_k ⊢
            constructor <;> linarith)
          (by rw [hd_eq]; exact hDc) hchk; rw [hd_eq, hc_eq] at hc
        have hq := taum_ear_quasiconcave_Icc ha0 ha1 ha2 (le_refl 0) hdB0_lo hc0.le hle_cur hDc;
          simp only [zero_mul, add_zero] at hq; exact le_trans (le_min (by linarith) hc) hq
      · have hres := taum_ear_quasiconcave_to_flat_nonneg (B := lb_val) ha0 ha1 ha2 (le_refl 0)
          hdB0_lo hc0.le hD (by linarith) hDB0.le (by simp; linarith) (by simp; linarith)
        simpa only [zero_mul, add_zero] using hres
    by_cases hc1 : e ≤ dB1
    · refine ⟨1, by dsimp only [bk6Lo, dB0] at *; linarith, mkBucketSec dB1 (59 / 25) (-(7 / 40))
      (762 / 100) (240 / 100) ⟨59, 24⟩ (mkQ 77 50) (mkQ 7 40) boxPh6T1EarB1 treePh6T1EarB1
        (by simp [Box6Pent, boxPh6T1EarB1, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
          vec6_5_ph]) (by dsimp [dB0, dB1]; linarith) hc1 (by dsimp [dB1]; linarith)
        (by norm_num) (by dsimp [dB1]; unfold deltaX4; nlinarith only [hs1, hs2, hdiff, ha1, ha2,
          h12])
        (fun y hy => by unfold upsX; obtain ⟨s1, s2, s3, s4, s5⟩ := sq_sub2_bounds hy; rw [show y =
          (y - 2) + 2 by ring]; nlinarith only [s1, s2, s3, s4, s5])
        (by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) (by dsimp [dB1]; norm_num
          [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) (by norm_num [mkQ, qrToQ,
          Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ])
        (by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) (by norm_num [mkQ, qrToQ,
          Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) certPh6T1EarB1 (by norm_num) (by positivity) (by
          positivity)⟩
    · push Not at hc1
      by_cases hc2 : e ≤ dB2
      · refine ⟨2, by dsimp only [bk6Lo, dB1] at *; linarith, mkBucketSec dB2 (11 / 5) (-(69 / 200))
        (734 / 100) (209 / 100) ⟨11, 4⟩ (mkQ 33 20) (mkQ 69 200) boxPh6T1EarB2 treePh6T1EarB2
          (by simp [Box6Pent, boxPh6T1EarB2, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
            vec6_5_ph]) (by dsimp [dB0, dB2]; linarith) hc2 (by dsimp [dB2]; linarith)
          (by norm_num) (by dsimp [dB2]; unfold deltaX4; nlinarith only [hs1, hs2, hdiff, ha1, ha2,
            h12])
          (fun y hy => by unfold upsX; obtain ⟨s1, s2, s3, s4, s5⟩ := sq_sub2_bounds hy; rw [show y
            = (y - 2) + 2 by ring]; nlinarith only [s1, s2, s3, s4, s5])
          (by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) (by dsimp [dB2]; norm_num
            [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) (by norm_num [mkQ, qrToQ,
            Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ])
          (by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) (by norm_num [mkQ,
            qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) certPh6T1EarB2 (by norm_num) (by
            positivity) (by positivity)⟩
      · push Not at hc2
        by_cases hc3 : e ≤ dB3
        · refine ⟨3, by dsimp only [bk6Lo, dB2] at *; linarith, mkBucketSec dB3 (52 / 25) (-(59 /
          125)) (710 / 100) (187 / 100) ⟨52, 24⟩ (mkQ 173 100) (mkQ 59 125) boxPh6T1EarB3
          treePh6T1EarB3
            (by simp [Box6Pent, boxPh6T1EarB3, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph,
              vec6_4_ph, vec6_5_ph]) (by dsimp [dB0, dB3]; linarith) hc3 (by dsimp [dB3]; exact
              le_rfl)
            (by norm_num) (by dsimp [dB3]; unfold deltaX4; nlinarith only [hs1, hs2, hdiff, ha1,
              ha2, h12])
            (fun y hy => by unfold upsX; obtain ⟨s1, s2, s3, s4, s5⟩ := sq_sub2_bounds hy; rw [show
              y = (y - 2) + 2 by ring]; nlinarith only [s1, s2, s3, s4, s5])
            (by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) (by dsimp [dB3]; norm_num
              [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) (by norm_num [mkQ, qrToQ,
              Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ])
            (by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) (by norm_num [mkQ,
              qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) certPh6T1EarB3 (by norm_num) (by
              positivity) (by positivity)⟩
        · push Not at hc3; refine ⟨4, by dsimp only [bk6Lo, dB3] at *; linarith, ?_⟩
          have hq := taum_ear_quasiconcave_to_flat_nonneg (B := -(69 / 125)) ha0 ha1 ha2 (le_refl 0)
            (by dsimp only [dB0]; linarith) hc0.le hD (by dsimp only [dB0]; linarith) hDB0.le (by
              simp; linarith) (by simp; linarith)
          simpa [bk6Lb] using hq

/-! ## 5. 35 Ordered `6T1_Mid` Bucket Certs + `S_3` Sorting -/

private lemma bk6Spec_eq_bk6Lo (b : Fin 5) (a c : ℝ) :
    (qrToQ (bk6Spec b.val).2.1 : ℝ) + (qrToQ (bk6Spec b.val).2.2 : ℝ) * (a + c) = bk6Lo b a c := by
  rcases b with ⟨b, hb⟩; interval_cases b <;> (simp only [bk6Spec, bk6Lo]; norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ])

private lemma mid6T1_eval_one (b0 b1 b2 : Fin 5) {cGoal : OxI.QR} (symPairs : List (Fin 6 × Fin 6))
  {tree : LpTreeL2Plus}
    {y0 y1 y2 : ℝ} (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63
      / 25)
    (hsym : ∀ p ∈ symPairs, (![y0, y1, y2, (2 : ℝ), 2, 2] : Fin 6 → ℝ) p.1 ≤ (![y0, y1, y2, (2 : ℝ),
      2, 2] : Fin 6 → ℝ) p.2)
    (hchk : checkPhTree3 [evPh3Mid6 b0.val b1.val b2.val cGoal] symPairs boxPh6T1Mid_000 tree =
      true)
    (hc : (qrToQ cGoal : ℝ) = -(712 / 1000 : ℝ) + bk6Lb b0 + bk6Lb b1 + bk6Lb b2 := by
      norm_num [bk6Lb, bk6Spec, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) :
    (712 / 1000 : ℝ) - bk6Lb b0 - bk6Lb b1 - bk6Lb b2 ≤ taum y0 y1 y2 (bk6Lo b0 y1 y2) (bk6Lo b1 y0
      y2) (bk6Lo b2 y0 y1) := by
  let x : Fin 6 → ℝ := ![y0, y1, y2, 2, 2, 2]
  have hx := box_mem_pent (box := boxPh6T1Mid_000) y0 y1 y2 ⟨63, 24⟩ (63 / 25) qr_val_252_ph
    (by simp [Box6Pent, boxPh6T1Mid_000, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
      vec6_5_ph]) h0 h1 h2
  have hpos := box_pos3_mem (b := boxPh6T1Mid_000) (by simp [boxPh6T1Mid_000, vec6_0_ph,
    qr_val_2_ph])
    (by simp [boxPh6T1Mid_000, vec6_1_ph, qr_val_2_ph]) (by simp [boxPh6T1Mid_000, vec6_2_ph,
      qr_val_2_ph])
  have ha : (mkSBox56 boxPh6T1Mid_000).a.a3 = false ∧ (mkSBox56 boxPh6T1Mid_000).a.a4 = false ∧
    (mkSBox56 boxPh6T1Mid_000).a.a5 = false := by
    simp [mkSBox56, mkSBox56K, boxPh6T1Mid_000, vec6_3_ph, vec6_4_ph, vec6_5_ph,
      Kepler.Nli.Engines.OxCompact.qrRad, packQRUpNat56K]; rfl
  have hres := evPh3Mid6_pos_j3 b0.val b1.val b2.val cGoal boxPh6T1Mid_000 ha symPairs tree hpos
    hchk x hx hsym
  have hd3 : lin3Dd3 (qrToQ (bk6Spec b0.val).2.1 : ℝ) 0 (qrToQ (bk6Spec b0.val).2.2 : ℝ) x = bk6Lo
    b0 y1 y2 := by
    simp only [lin3Dd3, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul,
      add_zero]; exact bk6Spec_eq_bk6Lo b0 y1 y2
  have hd4 : lin3Dd4 (qrToQ (bk6Spec b1.val).2.1 : ℝ) (qrToQ (bk6Spec b1.val).2.2 : ℝ) x = bk6Lo b1
    y0 y2 := by
    simp only [lin3Dd4, x, Matrix.cons_val_zero, Matrix.cons_val]; exact bk6Spec_eq_bk6Lo b1 y0 y2
  have hd5 : lin3Dd5 (qrToQ (bk6Spec b2.val).2.1 : ℝ) (qrToQ (bk6Spec b2.val).2.2 : ℝ) x = bk6Lo b2
    y0 y1 := by
    simp only [lin3Dd5, x, Matrix.cons_val_zero, Matrix.cons_val_one]; exact bk6Spec_eq_bk6Lo b2 y0
      y1
  have hDpos := ph_6T1_mid_delta_pos_of_le_173 h0 h1 h2 (bk6Lo_bounds b0 h1 h2) (bk6Lo_bounds b1 h0
    h2) (bk6Lo_bounds b2 h0 h1)
  simp only [lin3DDirectTaumTarget, hd3, hd4, hd5, hc, x, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, zero_mul, add_zero, hDpos, ↓reduceIte] at hres; linarith

private lemma mid6T1_eval_eq3 (b : Fin 5) {cGoal : OxI.QR} {tree : LpTreeL2Plus}
    {y0 y1 y2 : ℝ} (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63
      / 25)
    (hchk : checkPhTree3 [evPh3Mid6 b.val b.val b.val cGoal] [(0, 1), (1, 2)] boxPh6T1Mid_000 tree =
      true)
    (hc : (qrToQ cGoal : ℝ) = -(712 / 1000 : ℝ) + bk6Lb b + bk6Lb b + bk6Lb b := by norm_num [bk6Lb,
      bk6Spec, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) :
    (712 / 1000 : ℝ) - bk6Lb b - bk6Lb b - bk6Lb b ≤ taum y0 y1 y2 (bk6Lo b y1 y2) (bk6Lo b y0 y2)
      (bk6Lo b y0 y1) :=
  s3_sort (P := fun a0 a1 a2 => (2 ≤ a0 ∧ a0 ≤ 63 / 25) → (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤
    63 / 25) →
      (712 / 1000 : ℝ) - bk6Lb b - bk6Lb b - bk6Lb b ≤ taum a0 a1 a2 (bk6Lo b a1 a2) (bk6Lo b a0 a2)
        (bk6Lo b a0 a1))
    (fun a0 a1 a2 H ha0 ha1 ha2 => by
      have h := H ha0 ha2 ha1
      rwa [bk6Lo_comm b a1 a2, taum_swap23_5] at h)
    (fun a0 a1 a2 H ha0 ha1 ha2 => by
      have h := H ha1 ha2 ha0
      rwa [bk6Lo_comm b a0 a2, bk6Lo_comm b a0 a1, taum_cyc_5] at h)
    (fun a0 a1 a2 h01 h12 ha0 ha1 ha2 => mid6T1_eval_one b b b [(0, 1), (1, 2)] ha0 ha1 ha2
      (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with
        rfl | rfl <;> simpa) hchk hc)
    y0 y1 y2 h0 h1 h2

private lemma mid6T1_eval_eq01 (b0 b2 : Fin 5) {cGoal : OxI.QR} {tree : LpTreeL2Plus}
    {y0 y1 y2 : ℝ} (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63
      / 25)
    (hchk : checkPhTree3 [evPh3Mid6 b0.val b0.val b2.val cGoal] [(0, 1)] boxPh6T1Mid_000 tree =
      true)
    (hc : (qrToQ cGoal : ℝ) = -(712 / 1000 : ℝ) + bk6Lb b0 + bk6Lb b0 + bk6Lb b2 := by norm_num
      [bk6Lb, bk6Spec, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) :
    (712 / 1000 : ℝ) - bk6Lb b0 - bk6Lb b0 - bk6Lb b2 ≤ taum y0 y1 y2 (bk6Lo b0 y1 y2) (bk6Lo b0 y0
      y2) (bk6Lo b2 y0 y1) :=
  (le_total y0 y1).elim
    (fun h01 => mid6T1_eval_one b0 b0 b2 [(0, 1)] h0 h1 h2 (fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      simpa) hchk hc)
    (fun h10 => by
      have hs := mid6T1_eval_one b0 b0 b2 [(0, 1)] h1 h0 h2 (fun p hp => by
        simp only [List.mem_singleton] at hp
        subst hp
        simpa) hchk hc
      rwa [show taum y1 y0 y2 (bk6Lo b0 y0 y2) (bk6Lo b0 y1 y2) (bk6Lo b2 y1 y0) = taum y0 y1 y2
        (bk6Lo b0 y1 y2) (bk6Lo b0 y0 y2) (bk6Lo b2 y0 y1) by
        rw [bk6Lo_comm b2 y0 y1, ← taum_cyc_5 y0 y1 y2, ← taum_swap23_5 y1 y2 y0, taum_cyc_5 y2 y1
          y0]] at hs)

private lemma mid6T1_eval_eq12 (b0 b1 : Fin 5) {cGoal : OxI.QR} {tree : LpTreeL2Plus}
    {y0 y1 y2 : ℝ} (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63
      / 25)
    (hchk : checkPhTree3 [evPh3Mid6 b0.val b1.val b1.val cGoal] [(1, 2)] boxPh6T1Mid_000 tree =
      true)
    (hc : (qrToQ cGoal : ℝ) = -(712 / 1000 : ℝ) + bk6Lb b0 + bk6Lb b1 + bk6Lb b1 := by norm_num
      [bk6Lb, bk6Spec, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) :
    (712 / 1000 : ℝ) - bk6Lb b0 - bk6Lb b1 - bk6Lb b1 ≤ taum y0 y1 y2 (bk6Lo b0 y1 y2) (bk6Lo b1 y0
      y2) (bk6Lo b1 y0 y1) :=
  (le_total y1 y2).elim
    (fun h12 => mid6T1_eval_one b0 b1 b1 [(1, 2)] h0 h1 h2 (fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      simpa) hchk hc)
    (fun h21 => by
      have hs := mid6T1_eval_one b0 b1 b1 [(1, 2)] h0 h2 h1 (fun p hp => by
        simp only [List.mem_singleton] at hp
        subst hp
        simpa) hchk hc
      rwa [show taum y0 y2 y1 (bk6Lo b0 y2 y1) (bk6Lo b1 y0 y1) (bk6Lo b1 y0 y2) = taum y0 y1 y2
        (bk6Lo b0 y1 y2) (bk6Lo b1 y0 y2) (bk6Lo b1 y0 y1) by
        rw [bk6Lo_comm b0 y1 y2, taum_swap23_5]] at hs)

private lemma ph_6T1_mid_ordered (b0 b1 b2 : Fin 5) (h01 : b0 ≤ b1) (h12 : b1 ≤ b2)
    {y0 y1 y2 : ℝ} (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63
      / 25) :
    (712 / 1000 : ℝ) - bk6Lb b0 - bk6Lb b1 - bk6Lb b2 ≤
      taum y0 y1 y2 (bk6Lo b0 y1 y2) (bk6Lo b1 y0 y2) (bk6Lo b2 y0 y1) := by
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> (try exact absurd h01 (by decide)) <;> (try
    exact absurd h12 (by decide))
  · exact mid6T1_eval_eq3 0 h0 h1 h2 certPh6T1Mid_000
  · exact mid6T1_eval_eq01 0 1 h0 h1 h2 certPh6T1Mid_001
  · exact mid6T1_eval_eq01 0 2 h0 h1 h2 certPh6T1Mid_002
  · exact mid6T1_eval_eq01 0 3 h0 h1 h2 certPh6T1Mid_003
  · exact mid6T1_eval_eq01 0 4 h0 h1 h2 certPh6T1Mid_004
  · exact mid6T1_eval_eq12 0 1 h0 h1 h2 certPh6T1Mid_011
  · exact mid6T1_eval_one 0 1 2 [] h0 h1 h2 (by simp) certPh6T1Mid_012
  · exact mid6T1_eval_one 0 1 3 [] h0 h1 h2 (by simp) certPh6T1Mid_013
  · exact mid6T1_eval_one 0 1 4 [] h0 h1 h2 (by simp) certPh6T1Mid_014
  · exact mid6T1_eval_eq12 0 2 h0 h1 h2 certPh6T1Mid_022
  · exact mid6T1_eval_one 0 2 3 [] h0 h1 h2 (by simp) certPh6T1Mid_023
  · exact mid6T1_eval_one 0 2 4 [] h0 h1 h2 (by simp) certPh6T1Mid_024
  · exact mid6T1_eval_eq12 0 3 h0 h1 h2 certPh6T1Mid_033
  · exact mid6T1_eval_one 0 3 4 [] h0 h1 h2 (by simp) certPh6T1Mid_034
  · exact mid6T1_eval_eq12 0 4 h0 h1 h2 certPh6T1Mid_044
  · exact mid6T1_eval_eq3 1 h0 h1 h2 certPh6T1Mid_111
  · exact mid6T1_eval_eq01 1 2 h0 h1 h2 certPh6T1Mid_112
  · exact mid6T1_eval_eq01 1 3 h0 h1 h2 certPh6T1Mid_113
  · exact mid6T1_eval_eq01 1 4 h0 h1 h2 certPh6T1Mid_114
  · exact mid6T1_eval_eq12 1 2 h0 h1 h2 certPh6T1Mid_122
  · exact mid6T1_eval_one 1 2 3 [] h0 h1 h2 (by simp) certPh6T1Mid_123
  · exact mid6T1_eval_one 1 2 4 [] h0 h1 h2 (by simp) certPh6T1Mid_124
  · exact mid6T1_eval_eq12 1 3 h0 h1 h2 certPh6T1Mid_133
  · exact mid6T1_eval_one 1 3 4 [] h0 h1 h2 (by simp) certPh6T1Mid_134
  · exact mid6T1_eval_eq12 1 4 h0 h1 h2 certPh6T1Mid_144
  · exact mid6T1_eval_eq3 2 h0 h1 h2 certPh6T1Mid_222
  · exact mid6T1_eval_eq01 2 3 h0 h1 h2 certPh6T1Mid_223
  · exact mid6T1_eval_eq01 2 4 h0 h1 h2 certPh6T1Mid_224
  · exact mid6T1_eval_eq12 2 3 h0 h1 h2 certPh6T1Mid_233
  · exact mid6T1_eval_one 2 3 4 [] h0 h1 h2 (by simp) certPh6T1Mid_234
  · exact mid6T1_eval_eq12 2 4 h0 h1 h2 certPh6T1Mid_244
  · exact mid6T1_eval_eq3 3 h0 h1 h2 certPh6T1Mid_333
  · exact mid6T1_eval_eq01 3 4 h0 h1 h2 certPh6T1Mid_334
  · exact mid6T1_eval_eq12 3 4 h0 h1 h2 certPh6T1Mid_344
  · exact mid6T1_eval_eq3 4 h0 h1 h2 certPh6T1Mid_444

theorem ph_6T1_mid_bucket (b0 b1 b2 : Fin 5)
    {y0 y1 y2 : ℝ} (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63
      / 25) :
    (712 / 1000 : ℝ) - bk6Lb b0 - bk6Lb b1 - bk6Lb b2 ≤ taum y0 y1 y2 (bk6Lo b0 y1 y2) (bk6Lo b1 y0
      y2) (bk6Lo b2 y0 y1) :=
  s3_sort (P := fun c0 c1 c2 => ∀ a0 a1 a2 : ℝ, (2 ≤ a0 ∧ a0 ≤ 63 / 25) → (2 ≤ a1 ∧ a1 ≤ 63 / 25) →
    (2 ≤ a2 ∧ a2 ≤ 63 / 25) →
      (712 / 1000 : ℝ) - bk6Lb c0 - bk6Lb c1 - bk6Lb c2 ≤ taum a0 a1 a2 (bk6Lo c0 a1 a2) (bk6Lo c1
        a0 a2) (bk6Lo c2 a0 a1))
    (fun c0 c1 c2 H a0 a1 a2 ha0 ha1 ha2 => by
      have h := H a0 a2 a1 ha0 ha2 ha1
      rw [bk6Lo_comm c0 a1 a2, taum_swap23_5] at h
      linarith)
    (fun c0 c1 c2 H a0 a1 a2 ha0 ha1 ha2 => by
      have h := H a1 a2 a0 ha1 ha2 ha0
      rw [bk6Lo_comm c1 a0 a2, bk6Lo_comm c2 a0 a1, taum_cyc_5] at h
      linarith)
    (fun c0 c1 c2 h01 h12 a0 a1 a2 ha0 ha1 ha2 => ph_6T1_mid_ordered c0 c1 c2 h01 h12 ha0 ha1 ha2)
      b0 b1 b2 y0 y1 y2 h0 h1 h2

/-! ## 6. Main `6T1` Theorem (`poly6_6T1_ge_0712`) -/

theorem poly6_6T1_ge_0712 {d_min : ℝ} (hd_lo : 2 ≤ d_min) {v : Fin 6 → V3}
    (hv : v ∈ Poly6 d_min) (heq2 : ∀ i : Fin 6, dist (v i) (v (i + 1)) = 2) (hdiag2 : ∀ i : Fin 6,
      3.01 ≤ dist (v i) (v (i + 2))) :
    (712 / 1000 : ℝ) ≤ tau6 v := by
  have hnorm : ∀ k : Fin 6, 2 ≤ ‖v k‖ ∧ ‖v k‖ ≤ 63 / 25 := fun k => ⟨(hv.1 k).1, by linarith [(hv.1
    k).2]⟩
  have he01 := heq2 0; have he12 := heq2 1; have he23 := heq2 2; have he34 := heq2 3; have he45 :=
    heq2 4; have he50 := heq2 5
  simp only [zero_add, Fin.reduceAdd] at he01 he12 he23 he34 he45 he50
  have hd02 : 301 / 100 ≤ dist (v 0) (v 2) := by
    have h := hdiag2 0
    simp only [zero_add] at h
    linarith
  have hd24 : 301 / 100 ≤ dist (v 2) (v 4) := by
    have h := hdiag2 2
    simp only [Fin.reduceAdd] at h
    linarith
  have hd40 : 301 / 100 ≤ dist (v 4) (v 0) := by
    have h := hdiag2 4
    simp only [Fin.reduceAdd] at h
    linarith
  have hDe0 : 0 ≤ deltaY ‖v 1‖ ‖v 0‖ ‖v 2‖ (dist (v 0) (v 2)) 2 2 := by
    have h := deltaY_nonneg_of_v3 (v 1) (v 0) (v 2)
    rwa [he12, dist_comm (v 1) (v 0), he01] at h
  have hDe1 : 0 ≤ deltaY ‖v 3‖ ‖v 2‖ ‖v 4‖ (dist (v 2) (v 4)) 2 2 := by
    have h := deltaY_nonneg_of_v3 (v 3) (v 2) (v 4)
    rwa [he34, dist_comm (v 3) (v 2), he23] at h
  have hDe2 : 0 ≤ deltaY ‖v 5‖ ‖v 4‖ ‖v 0‖ (dist (v 4) (v 0)) 2 2 := by
    have h := deltaY_nonneg_of_v3 (v 5) (v 4) (v 0)
    rwa [he50, dist_comm (v 5) (v 4), he45] at h
  obtain ⟨b0, hb0_lo, hb0_tau⟩ := ph_6T1_ear_bucket (hnorm 3) (hnorm 2) (hnorm 4) hd24 hDe1
  obtain ⟨b1, hb1_lo, hb1_tau⟩ := ph_6T1_ear_bucket (hnorm 5) (hnorm 4) (hnorm 0) hd40 hDe2
  obtain ⟨b2, hb2_lo, hb2_tau⟩ := ph_6T1_ear_bucket (hnorm 1) (hnorm 0) (hnorm 2) hd02 hDe0
  have hb1_lo' : bk6Lo b1 ‖v 0‖ ‖v 4‖ ≤ dist (v 0) (v 4) := by
    rw [bk6Lo_comm b1 ‖v 4‖ ‖v 0‖, dist_comm (v 0) (v 4)]
    exact hb1_lo
  have hb1_hi : dist (v 0) (v 4) ≤ ear6Hi ‖v 0‖ ‖v 4‖ := by
    have hhi := ph_6T1_ear_le_hi (hnorm 5) (hnorm 4) (hnorm 0) hd40 hDe2
    rw [dist_comm (v 0) (v 4)]
    unfold ear6Hi at hhi ⊢
    linarith
  have hcol := ph_6T1_mid_collapse3 (hnorm 0) (hnorm 2) (hnorm 4)
    ⟨(bk6Lo_bounds b0 (hnorm 2) (hnorm 4)).1, hb0_lo, ph_6T1_ear_le_hi (hnorm 3) (hnorm 2) (hnorm 4)
      hd24 hDe1⟩
    ⟨(bk6Lo_bounds b1 (hnorm 0) (hnorm 4)).1, hb1_lo', hb1_hi⟩
    ⟨(bk6Lo_bounds b2 (hnorm 0) (hnorm 2)).1, hb2_lo, ph_6T1_ear_le_hi (hnorm 1) (hnorm 0) (hnorm 2)
      hd02 hDe0⟩ (deltaY_nonneg_of_v3 (v 0) (v 2) (v 4))
  have hmid := ph_6T1_mid_bucket b0 b1 b2 (hnorm 0) (hnorm 2) (hnorm 4)
  rw [poly6_6T1_split hd_lo hv, show tauTri (v 1) (v 0) (v 2) = taum ‖v 1‖ ‖v 0‖ ‖v 2‖ (dist (v 0)
    (v 2)) 2 2 by unfold tauTri; rw [he12, dist_comm (v 1) (v 0), he01],
    show tauTri (v 3) (v 2) (v 4) = taum ‖v 3‖ ‖v 2‖ ‖v 4‖ (dist (v 2) (v 4)) 2 2 by
      unfold tauTri
      rw [he34, dist_comm (v 3) (v 2), he23],
    show tauTri (v 5) (v 4) (v 0) = taum ‖v 5‖ ‖v 4‖ ‖v 0‖ (dist (v 4) (v 0)) 2 2 by
      unfold tauTri
      rw [he50, dist_comm (v 5) (v 4), he45],
    show tauTri (v 0) (v 2) (v 4) = taum ‖v 0‖ ‖v 2‖ ‖v 4‖ (dist (v 2) (v 4)) (dist (v 0) (v 4))
      (dist (v 0) (v 2)) from rfl]
  linarith

end Kepler.Text.Local.PentHexDirect
