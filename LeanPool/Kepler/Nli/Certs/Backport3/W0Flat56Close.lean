/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.StaticBridge.LpIneqProps
public import LeanPool.Kepler.Nli.Certs.Backport3.Backport3PolyClose
public import LeanPool.Kepler.Nli.Engines.LpCompact.AnalyticLpSound
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.AnalyticExtSound
public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesFold

public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesEulerCos
public import LeanPool.Kepler.Nli.Certs.Backport3.W0.Cert3862621143Side
public import LeanPool.Kepler.Nli.Certs.Backport3.W0.Cert4667071578
public import LeanPool.Kepler.Nli.Certs.Backport3.W0.Cert181212899S0
public import LeanPool.Kepler.Nli.Certs.Backport3.W0.Cert181212899S1

/-!
# W0Flat56Close

Kepler.Nli.Backport3.W0Flat56Close — Unified `FlatCore (flat56)` Wave W0 LP Closure.

Migrates ALL 5 Wave W0 LP NLI theorems onto `Kepler.Nli.Engines.LpCompact.FlatCore` (`flat56`),
removing all dependencies on `Kepler.Nli.LpCompact.W0.*`, `CloseW0`, and
`Kepler.Nli.Slim.DeltaXCorners`:
  1. `lpW0Flat56_3862621143_side : lpIneqStatement_098` + `nliLp_3862621143_side`
  2. `lpW0Flat56_4667071578 : lpIneqStatement_086` + `nliLp_4667071578`
  3. `lpW0Flat56_181212899_1 : lpIneqStatement_048` + `nliLp_181212899_1`
  4. `lpW0Flat56_181212899_3 : lpIneqStatement_046` + `nliLp_181212899_3`
  5. `lpW0Flat56_181212899_5 : lpIneqStatement_044` + `nliLp_181212899_5`

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/

@[expose] public section

namespace Kepler.Nli.Backport3

open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Assembly (lpIneqProp lpIneqIds
  lpIneqStatement_044 lpIneqStatement_046 lpIneqStatement_048
  lpIneqStatement_086 lpIneqStatement_098)
open Kepler.Nli.Backport3.Backport3PolyClose (deltaY_pos_of_252 deltaY_pos_of_301 deltaY_pos_of_s8)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6 deltaXY mk2 mkc mks mk7)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Tier1Diet.AnalyticExt
open Kepler.Nli.Backport3.W0


/-! ## 1. `AnalyticLp` / `AnalyticExt` Soundness Wrappers for the 4 Wave-W0 Adapters -/

private theorem cleanDeriv_pos_of_treeExt (slot : Fin 3) (negate : Bool) (aDih : OxI.QR)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeExt [.cleanDeriv slot negate aDih] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < cleanDerivTarget slot negate (qrToQ aDih : ℝ) x := fun x hx hsym =>
  checkLpTreeExt_1_sound (.cleanDeriv slot negate aDih)
    (cleanDerivTarget slot negate (qrToQ aDih : ℝ)) none root
    (specExt_cleanDeriv slot negate aDih root) symPairs tree hchk x hx hsym trivial

private theorem dirtyDeriv_pos_of_treeExt (kDirty : Fin 3) (negate : Bool) (aDih : OxI.QR)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2)
    (hchk : checkLpTreeExt [.dirtyDeriv kDirty negate aDih] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < dirtyDerivTarget kDirty negate (qrToQ aDih : ℝ) x := fun x hx hsym =>
  checkLpTreeExt_1_sound (.dirtyDeriv kDirty negate aDih)
    (dirtyDerivTarget kDirty negate (qrToQ aDih : ℝ)) none root
    (specExt_dirtyDeriv kDirty negate aDih root hpos) symPairs tree hchk x hx hsym trivial

private theorem eulerTaum_pos_of_treeExt (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : checkLpTreeExt [.eulerTaum aDih c0 cy] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := fun x
        hx hsym =>
  checkLpTreeExt_1_sound (.eulerTaum aDih c0 cy)
    (eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ))) none root
    (specExt_eulerTaum aDih c0 cy root hpos hu1 hu2 hu3 hea) symPairs tree hchk x hx hsym trivial

/-! ## 2. Elementary Analytic Box Helpers -/

private theorem upsX_pos_of_tri {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : c < a + b) (h2 : a < b + c) (h3 : b < a + c) :
    0 < upsX (a * a) (b * b) (c * c) := by
  have hfac : upsX (a * a) (b * b) (c * c) =
      (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by
    unfold upsX; ring
  rw [hfac]
  have p0 : 0 < a + b + c := by linarith
  have p1 : 0 < a + b - c := by linarith
  have p2 : 0 < a - b + c := by linarith
  have p3 : 0 < -a + b + c := by linarith
  positivity

private theorem upsX_pos_of_252 {a b c : ℝ}
    (ha : 2 ≤ a ∧ a ≤ 63 / 25) (hb : 2 ≤ b ∧ b ≤ 63 / 25) (hc : 2 ≤ c ∧ c ≤ 63 / 25) :
    0 < upsX (a * a) (b * b) (c * c) :=
  upsX_pos_of_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by
    linarith)

private theorem sq_252 {y : ℝ} (h : 2 ≤ y ∧ y ≤ 63 / 25) :
    (4 : ℝ) ≤ y * y ∧ y * y ≤ 63504 / 10000 := by
  have hy0 : (0 : ℝ) ≤ y := by linarith
  have hlo : (4 : ℝ) ≤ y * y := le_trans (by norm_num) (mul_le_mul h.1 h.1 (by norm_num) hy0)
  have hhi : y * y ≤ 63504 / 10000 := le_trans (mul_le_mul h.2 h.2 hy0 (by linarith)) (by norm_num)
  exact ⟨hlo, hhi⟩

private theorem sq_diff_le_sum {a b : ℝ}
    (ha : (4 : ℝ) ≤ a ∧ a ≤ 63504 / 10000) (hb : (4 : ℝ) ≤ b ∧ b ≤ 63504 / 10000) :
    (a - b) * (a - b) ≤ (23504 / 10000 : ℝ) * ((a - 4) + (b - 4)) := by
  have h1 : |a - b| ≤ 23504 / 10000 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |a - b| ≤ (a - 4) + (b - 4) := abs_le.mpr ⟨by linarith, by linarith⟩
  calc (a - b) * (a - b) = |a - b| * |a - b| := by rw [← sq, ← sq, sq_abs]
    _ ≤ (23504 / 10000 : ℝ) * ((a - 4) + (b - 4)) :=
      mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)

private theorem abs_t_lt_one_of_252 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hd : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    -1 < -(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
        (y1 * (Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
          2))⁻¹ ∧
    -(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
        (y1 * (Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
          2))⁻¹ < 1 := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  have hx1 := sq_252 h1; have hx2 := sq_252 h2; have hx3 := sq_252 h3
  have hx4 := sq_252 h4; have hx5 := sq_252 h5; have hx6 := sq_252 h6
  set u1 := upsX x1 x2 x6
  set u2 := upsX x1 x3 x5
  set d4 := deltaX4 x1 x2 x3 x4 x5 x6
  have hu1_eq : u1 = 2 * x1 * (x2 + x6) - x1 * x1 - (x2 - x6) * (x2 - x6) := by unfold u1 upsX; ring
  have hu2_eq : u2 = 2 * x1 * (x3 + x5) - x1 * x1 - (x3 - x5) * (x3 - x5) := by unfold u2 upsX; ring
  have hsq26 := sq_diff_le_sum hx2 hx6
  have hsq35 := sq_diff_le_sum hx3 hx5
  have hu1_lo : 16 * x1 - x1 * x1 ≤ u1 := by
    have hid : 2 * x1 * (x2 + x6) - 16 * x1 - (23504 / 10000 : ℝ) * ((x2 - 4) + (x6 - 4)) =
        (2 * x1 - 23504 / 10000) * ((x2 - 4) + (x6 - 4)) := by ring
    have hnn : 0 ≤ (2 * x1 - 23504 / 10000) * ((x2 - 4) + (x6 - 4)) :=
      mul_nonneg (by linarith only [hx1.1]) (by linarith only [hx2.1, hx6.1])
    linarith only [hu1_eq, hsq26, hid, hnn]
  have hu2_lo : 16 * x1 - x1 * x1 ≤ u2 := by
    have hid : 2 * x1 * (x3 + x5) - 16 * x1 - (23504 / 10000 : ℝ) * ((x3 - 4) + (x5 - 4)) =
        (2 * x1 - 23504 / 10000) * ((x3 - 4) + (x5 - 4)) := by ring
    have hnn : 0 ≤ (2 * x1 - 23504 / 10000) * ((x3 - 4) + (x5 - 4)) :=
      mul_nonneg (by linarith only [hx1.1]) (by linarith only [hx3.1, hx5.1])
    linarith only [hu2_eq, hsq35, hid, hnn]
  have hu1_hi : u1 ≤ (254016 / 10000 : ℝ) * x1 - x1 * x1 := by
    have hid : (254016 / 10000 : ℝ) * x1 - 2 * x1 * (x2 + x6) =
        2 * x1 * (127008 / 10000 - (x2 + x6)) := by ring
    have hnn : 0 ≤ 2 * x1 * (127008 / 10000 - (x2 + x6)) :=
      mul_nonneg (by linarith only [hx1.1]) (by linarith only [hx2.2, hx6.2])
    linarith only [hu1_eq, mul_self_nonneg (x2 - x6), hid, hnn]
  have hu2_hi : u2 ≤ (254016 / 10000 : ℝ) * x1 - x1 * x1 := by
    have hid : (254016 / 10000 : ℝ) * x1 - 2 * x1 * (x3 + x5) =
        2 * x1 * (127008 / 10000 - (x3 + x5)) := by ring
    have hnn : 0 ≤ 2 * x1 * (127008 / 10000 - (x3 + x5)) :=
      mul_nonneg (by linarith only [hx1.1]) (by linarith only [hx3.2, hx5.2])
    linarith only [hu2_eq, mul_self_nonneg (x3 - x5), hid, hnn]
  have hx1_neg : 2 * x1 * (x1 - 65984 / 10000) < 0 :=
    mul_neg_of_pos_of_neg (by linarith only [hx1.1]) (by linarith only [hx1.2])
  have hx1_ring : 2 * ((254016 / 10000 : ℝ) * x1 - x1 * x1) - 4 * (16 * x1 - x1 * x1) =
      2 * x1 * (x1 - 65984 / 10000) := by ring
  have hdiff_lt1 : 3 * (u1 - u2) < u1 + u2 := by linarith only [hu1_hi, hu2_lo, hx1_neg, hx1_ring]
  have hdiff_lt2 : 3 * (u2 - u1) < u1 + u2 := by linarith only [hu2_hi, hu1_lo, hx1_neg, hx1_ring]
  have hdiff_sq : 9 * (u1 - u2) ^ 2 < (u1 + u2) ^ 2 := by
    have hfac : (u1 + u2) ^ 2 - 9 * (u1 - u2) ^ 2 =
        ((u1 + u2) - 3 * (u1 - u2)) * ((u1 + u2) - 3 * (u2 - u1)) := by ring
    have hpos : 0 < ((u1 + u2) - 3 * (u1 - u2)) * ((u1 + u2) - 3 * (u2 - u1)) :=
      mul_pos (by linarith only [hdiff_lt1]) (by linarith only [hdiff_lt2])
    linarith only [hpos, hfac]
  have hd4_ub : 3 * d4 < u1 + u2 := by
    set s26 : ℝ := (63504 / 10000 - x2) + (63504 / 10000 - x6)
    set s35 : ℝ := (63504 / 10000 - x3) + (63504 / 10000 - x5)
    set a : ℝ := |x2 - x6|
    set b : ℝ := |x3 - x5|
    have ha_nn : 0 ≤ a := abs_nonneg _
    have hb_nn : 0 ≤ b := abs_nonneg _
    have ha_le : a ≤ 23504 / 10000 := abs_le.mpr ⟨by linarith only [hx2.1, hx6.2], by linarith only
      [hx2.2, hx6.1]⟩
    have hb_le : b ≤ 23504 / 10000 := abs_le.mpr ⟨by linarith only [hx3.1, hx5.2], by linarith only
      [hx3.2, hx5.1]⟩
    have ha_s : a ≤ s26 := abs_le.mpr
      ⟨by dsimp only [s26]; linarith only [hx2.1, hx6.2],
        by dsimp only [s26]; linarith only [hx2.2, hx6.1]⟩
    have hb_s : b ≤ s35 := abs_le.mpr
      ⟨by dsimp only [s35]; linarith only [hx3.1, hx5.2],
        by dsimp only [s35]; linarith only [hx3.2, hx5.1]⟩
    have ha_sq : (x2 - x6) * (x2 - x6) ≤ (23504 / 10000 : ℝ) * a := by
      have : (x2 - x6) * (x2 - x6) = a * a := by rw [show a = |x2 - x6| from rfl, ← sq, ← sq,
        sq_abs]
      rw [this]; exact mul_le_mul ha_le (le_refl a) ha_nn (by norm_num)
    have hb_sq : (x3 - x5) * (x3 - x5) ≤ (23504 / 10000 : ℝ) * b := by
      have : (x3 - x5) * (x3 - x5) = b * b := by rw [show b = |x3 - x5| from rfl, ← sq, ← sq,
        sq_abs]
      rw [this]; exact mul_le_mul hb_le (le_refl b) hb_nn (by norm_num)
    have hcross : 3 * (x5 - x3) * (x2 - x6) ≤ (3 / 2 : ℝ) * ((x3 - x5) * (x3 - x5) + (x2 - x6) * (x2
      - x6)) := by
      have hring : (3 / 2 : ℝ) * ((x3 - x5) * (x3 - x5) + (x2 - x6) * (x2 - x6)) - 3 * (x5 - x3) *
        (x2 - x6) =
          (3 / 2 : ℝ) * (((x5 - x3) - (x2 - x6)) * ((x5 - x3) - (x2 - x6))) := by ring
      have hsq' : 0 ≤ (3 / 2 : ℝ) * (((x5 - x3) - (x2 - x6)) * ((x5 - x3) - (x2 - x6))) :=
        mul_nonneg (by norm_num) (mul_self_nonneg _)
      linarith only [hring, hsq']
    have hid3 : u1 + u2 - 3 * d4 =
        6 * x1 * x4 + x1 * x1 - x1 * (254016 / 10000 - (s26 + s35)) -
          ((x2 - x6) * (x2 - x6) + (x3 - x5) * (x3 - x5) + 3 * (x5 - x3) * (x2 - x6)) := by
      unfold u1 u2 d4 upsX deltaX4 s26 s35; ring
    have hquad_x1 : (103936 / 10000 : ℝ) ≤ 6 * x1 * x4 + x1 * x1 - (254016 / 10000 : ℝ) * x1 := by
      have hring : 6 * x1 * x4 + x1 * x1 - (254016 / 10000 : ℝ) * x1 - 103936 / 10000 =
          6 * x1 * (x4 - 4) + (x1 - 4) * (x1 + 25984 / 10000) := by ring
      have hnn : 0 ≤ 6 * x1 * (x4 - 4) + (x1 - 4) * (x1 + 25984 / 10000) :=
        add_nonneg (mul_nonneg (by linarith only [hx1.1]) (by linarith only [hx4.1]))
          (mul_nonneg (by linarith only [hx1.1]) (by linarith only [hx1.1]))
      linarith only [hring, hnn]
    have hxs : 4 * (s26 + s35) ≤ x1 * (s26 + s35) := by
      have hring : x1 * (s26 + s35) - 4 * (s26 + s35) = (x1 - 4) * (s26 + s35) := by ring
      have hnn : 0 ≤ (x1 - 4) * (s26 + s35) :=
        mul_nonneg (by linarith only [hx1.1]) (by linarith only [ha_nn, hb_nn, ha_s, hb_s])
      linarith only [hring, hnn]
    have hxy_ring : x1 * (254016 / 10000 - (s26 + s35)) = (254016 / 10000 : ℝ) * x1 - x1 * (s26 +
      s35) := by ring
    linarith only [ha_sq, hb_sq, ha_s, hb_s, ha_le, hb_le, hcross, hid3, hquad_x1, hxs, hxy_ring]
  have hd4_eq : d4 = (x5 - x3) * (x2 - x6) + x1 * (x2 + x3 + x5 + x6 - x1 - 2 * x4) := by
    unfold d4 deltaX4; ring
  have hd4_lb : -25 < d4 := by
    have h1abs : |x5 - x3| ≤ 23504 / 10000 := abs_le.mpr ⟨by linarith only [hx5.1, hx3.2], by
      linarith only [hx5.2, hx3.1]⟩
    have h2abs : |x2 - x6| ≤ 23504 / 10000 := abs_le.mpr ⟨by linarith only [hx2.1, hx6.2], by
      linarith only [hx2.2, hx6.1]⟩
    have hcr_abs : |(x5 - x3) * (x2 - x6)| ≤ (23504 / 10000 : ℝ) * (23504 / 10000) := by
      rw [abs_mul]; exact mul_le_mul h1abs h2abs (abs_nonneg _) (by norm_num)
    have hcr : -(23504 / 10000 : ℝ) * (23504 / 10000) ≤ (x5 - x3) * (x2 - x6) := by
      linarith only [(abs_le.mp hcr_abs).1]
    have hmid : (-30512 / 10000 : ℝ) ≤ x2 + x3 + x5 + x6 - x1 - 2 * x4 := by
      linarith only [hx1.2, hx2.1, hx3.1, hx4.2, hx5.1, hx6.1]
    have hmul_lb : (63504 / 10000 : ℝ) * (-30512 / 10000) ≤ x1 * (x2 + x3 + x5 + x6 - x1 - 2 * x4)
      := by
      have hring : x1 * (x2 + x3 + x5 + x6 - x1 - 2 * x4) - (63504 / 10000 : ℝ) * (-30512 / 10000) =
          x1 * ((x2 + x3 + x5 + x6 - x1 - 2 * x4) - (-30512 / 10000)) + (63504 / 10000 - x1) *
            (30512 / 10000) := by ring
      have hnn : 0 ≤ x1 * ((x2 + x3 + x5 + x6 - x1 - 2 * x4) - (-30512 / 10000)) + (63504 / 10000 -
        x1) * (30512 / 10000) :=
        add_nonneg (mul_nonneg (by linarith only [hx1.1]) (by linarith only [hmid]))
          (mul_nonneg (by linarith only [hx1.2]) (by norm_num))
      linarith only [hring, hnn]
    linarith only [hd4_eq, hcr, hmul_lb]
  have hd4_lb2 : -(u1 + u2) < 3 * d4 := by
    have hring : (16 * x1 - x1 * x1) - 48 = (x1 - 4) * (12 - x1) := by ring
    have hnn : 0 ≤ (x1 - 4) * (12 - x1) := mul_nonneg (by linarith only [hx1.1]) (by linarith only
      [hx1.2])
    linarith only [hu1_lo, hu2_lo, hd4_lb, hring, hnn]
  have hd4_sq : 9 * d4 ^ 2 < (u1 + u2) ^ 2 := by
    have hfac : (u1 + u2) ^ 2 - 9 * d4 ^ 2 = ((u1 + u2) - 3 * d4) * ((u1 + u2) + 3 * d4) := by ring
    have hpos : 0 < ((u1 + u2) - 3 * d4) * ((u1 + u2) + 3 * d4) :=
      mul_pos (by linarith only [hd4_ub]) (by linarith only [hd4_lb2])
    linarith only [hpos, hfac]
  have hu12_gt : 2 * d4 ^ 2 < u1 * u2 := by
    have hid36 : 36 * (u1 * u2 - 2 * d4 ^ 2) =
        8 * ((u1 + u2) ^ 2 - 9 * d4 ^ 2) + ((u1 + u2) ^ 2 - 9 * (u1 - u2) ^ 2) := by ring
    linarith only [hdiff_sq, hd4_sq, hid36]
  have hid : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + d4 ^ 2 = u1 * u2 := by
    unfold u1 u2 d4 upsX deltaX deltaX4; ring
  have hsq_lt : d4 ^ 2 < (y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2)) ^ 2 := by
    have hsqrt_sq : Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) ^ 2 = deltaX x1 x2 x3 x4 x5 x6 :=
      Real.sq_sqrt (le_of_lt hd)
    have hrhs : (y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2)) ^ 2 =
        4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by
      calc (y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2)) ^ 2
          = 4 * (y1 * y1) * Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) ^ 2 := by ring
        _ = 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by rw [hsqrt_sq]
    have hlt_d : d4 ^ 2 < 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by linarith only [hu12_gt, hid]
    rwa [hrhs]
  have hden_pos : 0 < y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2) := by
    have hy1_pos : 0 < y1 := by linarith only [h1.1]
    have hs : 0 < Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) := Real.sqrt_pos.mpr hd
    positivity
  have hlt_abs : |d4| < y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2) := by
    rw [← abs_of_pos hden_pos]
    exact sq_lt_sq.mp hsq_lt
  obtain ⟨hd4_gt, hd4_lt⟩ := abs_lt.mp hlt_abs
  have hdiv_eq : -d4 * (y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2))⁻¹ =
      -(d4 / (y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2))) := by
    rw [neg_mul, div_eq_mul_inv]
  have hd1 : d4 / (y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2)) < 1 :=
    (div_lt_one hden_pos).mpr hd4_lt
  have hd2 : -1 < -(d4 / (y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2))) :=
    neg_lt_neg hd1
  have hd3 : -(d4 / (y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2))) < 1 := by
    have hneg1 : -d4 / (y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2)) < 1 :=
      (div_lt_one hden_pos).mpr (by linarith only [hd4_gt])
    rwa [← neg_div]
  rw [hdiv_eq]
  exact ⟨hd2, hd3⟩

private theorem lpDeltaCond_of_sub252 {root : CBox6}
    (hsub : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25) :
    LpDeltaCond root := by
  refine ⟨fun x hx i => by linarith [(hsub x hx i).1], fun x hx => ?_, fun x hx k hk => ?_, fun x hx
    k hk => ?_⟩
  · exact deltaY_pos_of_252 (hsub x hx 0) (hsub x hx 1) (hsub x hx 2) (hsub x hx 3)
      (hsub x hx 4) (hsub x hx 5)
  · have hb := hsub x hx
    have hd : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
      deltaY_pos_of_252 (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5)
    match k with
    | 0 =>
      simpa [cycPerm, deltaXY] using (abs_t_lt_one_of_252 (hb 0) (hb 1) (hb 2) (hb 3) (hb 4)
        (hb 5) hd).2
    | 1 =>
      have hd1 : deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) =
        deltaXY x := by
        unfold deltaXY deltaX; ring
      have h1 := (abs_t_lt_one_of_252 (hb 1) (hb 2) (hb 0) (hb 4) (hb 5) (hb 3) (by rw [hd1]; exact
        hd)).2
      simpa [cycPerm, hd1] using h1
    | 2 =>
      have hd2 : deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) =
        deltaXY x := by
        unfold deltaXY deltaX; ring
      have h2 := (abs_t_lt_one_of_252 (hb 2) (hb 0) (hb 1) (hb 5) (hb 3) (hb 4) (by rw [hd2]; exact
        hd)).2
      simpa [cycPerm, hd2] using h2
    | _ + 3 => omega
  · have hb := hsub x hx
    have hd : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
      deltaY_pos_of_252 (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5)
    match k with
    | 0 => simpa [cycPerm, deltaXY] using (abs_t_lt_one_of_252 (hb 0) (hb 1) (hb 2) (hb 3) (hb 4)
      (hb 5) hd).1
    | 1 =>
      have hd1 : deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) =
        deltaXY x := by
        unfold deltaXY deltaX; ring
      have h1 := (abs_t_lt_one_of_252 (hb 1) (hb 2) (hb 0) (hb 4) (hb 5) (hb 3) (by rw [hd1]; exact
        hd)).1
      simpa [cycPerm, hd1] using h1
    | 2 =>
      have hd2 : deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) =
        deltaXY x := by
        unfold deltaXY deltaX; ring
      have h2 := (abs_t_lt_one_of_252 (hb 2) (hb 0) (hb 1) (hb 5) (hb 3) (hb 4) (by rw [hd2]; exact
        hd)).1
      simpa [cycPerm, hd2] using h2
    | _ + 3 => omega

private theorem twoEulerAY_pos_of_252 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < twoEulerAY y1 y2 y3 y4 y5 y6 := by
  unfold twoEulerAY
  have hx1 := sq_252 h1; have hx2 := sq_252 h2; have hx3 := sq_252 h3
  have hx4 := sq_252 h4; have hx5 := sq_252 h5; have hx6 := sq_252 h6
  have ha1 : 0 < y2 * y2 + y3 * y3 - y4 * y4 := by linarith
  have ha2 : 0 < y1 * y1 + y3 * y3 - y5 * y5 := by linarith
  have ha3 : 0 < y1 * y1 + y2 * y2 - y6 * y6 := by linarith
  have hy1 : 0 < y1 := by linarith
  have hy2 : 0 < y2 := by linarith
  have hy3 : 0 < y3 := by linarith
  positivity

private def qr2 : OxI.QR := ⟨2, 0⟩
private def qr252 : OxI.QR := ⟨63, 24⟩
private def qr301 : OxI.QR := ⟨301, 99⟩
private def qr113 : OxI.QR := ⟨113, 49⟩
private def qrS8Hi : OxI.QR := ⟨2828427124747, 999999999999⟩

private theorem qr_le_sound {a b : OxI.QR} (h : a.le b = true) :
    (qrToQ a : ℝ) ≤ (qrToQ b : ℝ) := by
  unfold OxI.QR.le at h
  have h' := of_decide_eq_true h
  simp only [qrToQ_def]
  push_cast
  have ha : (0 : ℝ) < (a.d : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (b.d : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ ha hb]
  exact_mod_cast h'

private theorem qr2_val : (qrToQ qr2 : ℝ) = 2 := by simp [qr2, qrToQ_def]
private theorem qr252_val : (qrToQ qr252 : ℝ) = 63 / 25 := by simp [qr252, qrToQ_def]; norm_num
private theorem qr301_val : (qrToQ qr301 : ℝ) = 301 / 100 := by simp [qr301, qrToQ_def]; norm_num
private theorem qr113_val : (qrToQ qr113 : ℝ) = 113 / 50 := by simp [qr113, qrToQ_def]; norm_num
private theorem qrS8Hi_val : (qrToQ qrS8Hi : ℝ) = 2828427124747 / 1000000000000 := by
  simp [qrS8Hi, qrToQ_def]; norm_num

private def checkSubBoxQR (b : CBox6) (lo hi : OxI.QR) : Bool :=
  (List.finRange 6).all fun i => lo.le (b.lo i) && (b.hi i).le hi

private theorem checkSubBoxQR_sound {b : CBox6} {lo hi : OxI.QR}
    (hchk : checkSubBoxQR b lo hi = true) :
    ∀ x, (tBox b).mem x → ∀ i : Fin 6, (qrToQ lo : ℝ) ≤ x i ∧ x i ≤ (qrToQ hi : ℝ) := by
  simp only [checkSubBoxQR, List.all_eq_true, Bool.and_eq_true, List.mem_finRange, true_implies]
    at hchk
  intro x hx i
  have hi_ := hx i
  exact ⟨le_trans (qr_le_sound (hchk i).1) hi_.1, le_trans hi_.2 (qr_le_sound (hchk i).2)⟩

private theorem checkSub252_sound {b : CBox6}
    (hchk : checkSubBoxQR b qr2 qr252 = true) :
    ∀ x, (tBox b).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25 := by
  have h := checkSubBoxQR_sound hchk
  simpa only [qr2_val, qr252_val] using h

private theorem memVec6_of_checkQR (b : CBox6) (y1 y2 y3 y4 y5 y6 : ℝ)
    (l1 l2 l3 l4 l5 l6 u1 u2 u3 u4 u5 u6 : OxI.QR)
    (hchk : (b.lo 0).le l1 && u1.le (b.hi 0) &&
            (b.lo 1).le l2 && u2.le (b.hi 1) &&
            (b.lo 2).le l3 && u3.le (b.hi 2) &&
            (b.lo 3).le l4 && u4.le (b.hi 3) &&
            (b.lo 4).le l5 && u5.le (b.hi 4) &&
            (b.lo 5).le l6 && u6.le (b.hi 5) = true)
    (h1 : (qrToQ l1 : ℝ) ≤ y1 ∧ y1 ≤ (qrToQ u1 : ℝ))
    (h2 : (qrToQ l2 : ℝ) ≤ y2 ∧ y2 ≤ (qrToQ u2 : ℝ))
    (h3 : (qrToQ l3 : ℝ) ≤ y3 ∧ y3 ≤ (qrToQ u3 : ℝ))
    (h4 : (qrToQ l4 : ℝ) ≤ y4 ∧ y4 ≤ (qrToQ u4 : ℝ))
    (h5 : (qrToQ l5 : ℝ) ≤ y5 ∧ y5 ≤ (qrToQ u5 : ℝ))
    (h6 : (qrToQ l6 : ℝ) ≤ y6 ∧ y6 ≤ (qrToQ u6 : ℝ)) :
    (tBox b).mem (vec6 y1 y2 y3 y4 y5 y6) := by
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl0, hu0⟩, hl1⟩, hu1⟩, hl2⟩, hu2⟩, hl3⟩, hu3⟩, hl4⟩, hu4⟩, hl5⟩, hu5⟩
  intro i; match i with
  | 0 => exact ⟨le_trans (qr_le_sound hl0) h1.1, le_trans h1.2 (qr_le_sound hu0)⟩
  | 1 => exact ⟨le_trans (qr_le_sound hl1) h2.1, le_trans h2.2 (qr_le_sound hu1)⟩
  | 2 => exact ⟨le_trans (qr_le_sound hl2) h3.1, le_trans h3.2 (qr_le_sound hu2)⟩
  | 3 => exact ⟨le_trans (qr_le_sound hl3) h4.1, le_trans h4.2 (qr_le_sound hu3)⟩
  | 4 => exact ⟨le_trans (qr_le_sound hl4) h5.1, le_trans h5.2 (qr_le_sound hu4)⟩
  | 5 => exact ⟨le_trans (qr_le_sound hl5) h6.1, le_trans h6.2 (qr_le_sound hu5)⟩

private theorem eulerTaum_pos_of_sub252 (a c : OxI.QR) (cy : Fin 6 → OxI.QR)
    (b : CBox6) (tree : LpTreeL2Plus)
    (hsub : ∀ x, (tBox b).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
    (hchk : checkLpTreeExt [.eulerTaum a c cy] none [] b tree = true) :
    ∀ x, (tBox b).mem x →
      0 < eulerTaumTarget (qrToQ a : ℝ) (qrToQ c : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := fun x hx =>
  eulerTaum_pos_of_treeExt a c cy b [] tree
    (fun y hy => ⟨by linarith [(hsub y hy 0).1], by linarith [(hsub y hy 1).1], by linarith [(hsub y
      hy 2).1]⟩)
    (fun y hy => upsX_pos_of_252 (hsub y hy 0) (hsub y hy 1) (hsub y hy 5))
    (fun y hy => upsX_pos_of_252 (hsub y hy 1) (hsub y hy 2) (hsub y hy 3))
    (fun y hy => upsX_pos_of_252 (hsub y hy 0) (hsub y hy 2) (hsub y hy 4))
    (fun y hy => twoEulerAY_pos_of_252 (hsub y hy 0) (hsub y hy 1) (hsub y hy 2) (hsub y hy 3) (hsub
      y hy 4) (hsub y hy 5))
    hchk x hx (fun _ h => by cases h)

private theorem sqrt8_le_hi : sqrt8 ≤ (2828427124747 : ℝ) / 1000000000000 := by
  unfold sqrt8; rw [Real.sqrt_le_iff]; constructor <;> norm_num

private theorem lo_le_sqrt8 : (2828427124746 : ℝ) / 1000000000000 ≤ sqrt8 := by
  unfold sqrt8; rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

/-! ## 3. W0 Theorem 1: `3862621143 side` (`lpIneqStatement_098`) -/

theorem lpW0Flat56_3862621143_side : lpIneqStatement_098 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hh0 : (2 : ℝ) * h0 = 63 / 25 := by unfold h0; norm_num
  have h301 : (3.01 : ℝ) = 301 / 100 := by norm_num
  rw [hh0] at hy1 hy2 hy3 hy4 hy5 hy6
  rw [h301] at hy5
  have ha98 : (qrToQ a98 : ℝ) = -(453 / 1000 : ℝ) := by
    unfold a98; simp only [qrToQ_def]; norm_num [qrToQ_def]
  have hc98 : (qrToQ c98 : ℝ) = 777 / 2000 := by
    unfold c98; simp only [qrToQ_def]; norm_num [qrToQ_def]
  have hy1q : (qrToQ qr2 : ℝ) ≤ y1 ∧ y1 ≤ (qrToQ qr252 : ℝ) := by simpa [qr2_val, qr252_val] using
    hy1
  have hy2q : (qrToQ qr2 : ℝ) ≤ y2 ∧ y2 ≤ (qrToQ qr252 : ℝ) := by simpa [qr2_val, qr252_val] using
    hy2
  have hy3q : (qrToQ qr2 : ℝ) ≤ y3 ∧ y3 ≤ (qrToQ qr252 : ℝ) := by simpa [qr2_val, qr252_val] using
    hy3
  have hy4q : (qrToQ qr2 : ℝ) ≤ y4 ∧ y4 ≤ (qrToQ qr252 : ℝ) := by simpa [qr2_val, qr252_val] using
    hy4
  have hy6q : (qrToQ qr2 : ℝ) ≤ y6 ∧ y6 ≤ (qrToQ qr252 : ℝ) := by simpa [qr2_val, qr252_val] using
    hy6
  have h252q : (qrToQ qr252 : ℝ) ≤ (63 / 25 : ℝ) ∧ (63 / 25 : ℝ) ≤ (qrToQ qr252 : ℝ) := by
    rw [qr252_val]
    exact ⟨le_rfl, le_rfl⟩
  have h2q : (qrToQ qr2 : ℝ) ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ (qrToQ qr2 : ℝ) := by
    rw [qr2_val]
    exact ⟨le_rfl, le_rfl⟩
  have hs1 := cleanDeriv_pos_of_treeExt 1 false a98 box98_s1 [] tree98_s1 cert98_s1
  have hmono_y5 : MonotoneOn (fun c => taum y1 y2 y3 y4 c y6 + (-(453 / 1000 : ℝ)) * dihY y1 y2 y3
    y4 c y6)
      (Set.Icc (63 / 25) (301 / 100)) := by
    refine taumCombo_monoOn_y5 (-(453 / 1000 : ℝ)) y1 y2 y3 y4 (63 / 25) (301 / 100) y6
      (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num) ?_ ?_
    · intro c hc
      exact ⟨deltaY_pos_of_301 hy1 hy2 hy3 hy4 hc hy6,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by
          linarith [hc.1]) (by linarith [hc.1])⟩
    · intro c hc
      have hc' : (qrToQ qr252 : ℝ) ≤ c ∧ c ≤ (qrToQ qr301 : ℝ) := by
        rw [qr252_val, qr301_val]; exact ⟨le_of_lt hc.1, le_of_lt hc.2⟩
      have hmem := memVec6_of_checkQR box98_s1 y1 y2 y3 y4 c y6
        qr2 qr2 qr2 qr2 qr252 qr2 qr252 qr252 qr252 qr252 qr301 qr252 (by decide)
        hy1q hy2q hy3q hy4q hc' hy6q
      have hp := hs1 (vec6 y1 y2 y3 y4 c y6) hmem (fun _ h => by cases h)
      simpa [cleanDerivTarget, vec6, ha98] using hp
  have hle1 := hmono_y5 ⟨le_refl _, by norm_num⟩ hy5 hy5.1
  have hs2 := cleanDeriv_pos_of_treeExt 2 false a98 box98_s2 [] tree98_s2 cert98_s2
  have hmono_y6 : MonotoneOn (fun c => taum y1 y2 y3 y4 (63 / 25) c + (-(453 / 1000 : ℝ)) * dihY y1
    y2 y3 y4 (63 / 25) c)
      (Set.Icc 2 (63 / 25)) := by
    refine taumCombo_monoOn_y6 (-(453 / 1000 : ℝ)) y1 y2 y3 y4 (63 / 25) 2 (63 / 25)
      (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num) ?_ ?_
    · intro c hc
      exact ⟨deltaY_pos_of_252 hy1 hy2 hy3 hy4 ⟨by norm_num, le_refl _⟩ hc,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by
          linarith [hc.1]) (by linarith [hc.1])⟩
    · intro c hc
      have hc' : (qrToQ qr2 : ℝ) ≤ c ∧ c ≤ (qrToQ qr252 : ℝ) := by
        rw [qr2_val, qr252_val]; exact ⟨le_of_lt hc.1, le_of_lt hc.2⟩
      have hmem := memVec6_of_checkQR box98_s2 y1 y2 y3 y4 (63 / 25) c
        qr2 qr2 qr2 qr2 qr252 qr2 qr252 qr252 qr252 qr252 qr252 qr252 (by decide)
        hy1q hy2q hy3q hy4q h252q hc'
      have hp := hs2 (vec6 y1 y2 y3 y4 (63 / 25) c) hmem (fun _ h => by cases h)
      simpa [cleanDerivTarget, vec6, ha98] using hp
  have hle2 := hmono_y6 ⟨le_refl _, by norm_num⟩ hy6 hy6.1
  have hsub3 := checkSub252_sound (b := box98_s3) (by decide)
  have hs3 := dirtyDeriv_pos_of_treeExt 1 false a98 box98_s3 [] tree98_s3
    (fun x hx => ⟨by linarith [(hsub3 x hx 0).1], by linarith [(hsub3 x hx 1).1], by linarith
      [(hsub3 x hx 2).1]⟩) cert98_s3
  have hmono_y2 : MonotoneOn (fun c => taum y1 c y3 y4 (63 / 25) 2 + (-(453 / 1000 : ℝ)) * dihY y1 c
    y3 y4 (63 / 25) 2)
      (Set.Icc 2 (63 / 25)) := by
    refine taumCombo_monoOn_y2 (-(453 / 1000 : ℝ)) y1 2 (63 / 25) y3 y4 (63 / 25) 2
      (by linarith) (by linarith) (by norm_num) ?_ ?_
    · intro c hc
      exact ⟨deltaY_pos_of_252 hy1 hc hy3 hy4 ⟨by norm_num, le_refl _⟩ ⟨le_refl _, by norm_num⟩,
        upsX_pos_of_tri (by linarith [hc.1]) (by linarith) (by linarith) (by linarith [hc.1]) (by
          linarith [hc.2]) (by linarith [hc.1]),
        upsX_pos_of_tri (by linarith) (by linarith [hc.1]) (by norm_num) (by linarith [hc.1]) (by
          linarith [hc.1]) (by linarith [hc.2])⟩
    · intro c hc
      have hc' : (qrToQ qr2 : ℝ) ≤ c ∧ c ≤ (qrToQ qr252 : ℝ) := by simpa [qr2_val, qr252_val] using
        hc
      have hmem := memVec6_of_checkQR box98_s3 y1 c y3 y4 (63 / 25) 2
        qr2 qr2 qr2 qr2 qr252 qr2 qr252 qr252 qr252 qr252 qr252 qr2 (by decide)
        hy1q hc' hy3q hy4q h252q h2q
      have hp := hs3 (vec6 y1 c y3 y4 (63 / 25) 2) hmem (fun _ h => by cases h)
      simpa [dirtyDerivTarget, vec6, ha98] using hp
  have hle3 := hmono_y2 ⟨le_refl _, by norm_num⟩ hy2 hy2.1
  have hsub4 := checkSub252_sound (b := box98_s4) (by decide)
  have hs4 := dirtyDeriv_pos_of_treeExt 2 false a98 box98_s4 [] tree98_s4
    (fun x hx => ⟨by linarith [(hsub4 x hx 0).1], by linarith [(hsub4 x hx 1).1], by linarith
      [(hsub4 x hx 2).1]⟩) cert98_s4
  have hmono_y3 : MonotoneOn (fun c => taum y1 2 c y4 (63 / 25) 2 + (-(453 / 1000 : ℝ)) * dihY y1 2
    c y4 (63 / 25) 2)
      (Set.Icc 2 (63 / 25)) := by
    refine taumCombo_monoOn_y3 (-(453 / 1000 : ℝ)) y1 2 2 (63 / 25) y4 (63 / 25) 2
      (by linarith) (by norm_num) (by norm_num) ?_ ?_
    · intro c hc
      exact ⟨deltaY_pos_of_252 hy1 ⟨le_refl _, by norm_num⟩ hc hy4 ⟨by norm_num, le_refl _⟩ ⟨le_refl
        _, by norm_num⟩,
        upsX_pos_of_tri (by linarith) (by linarith [hc.1]) (by norm_num) (by linarith [hc.1]) (by
          linarith [hc.1]) (by linarith [hc.2]),
        upsX_pos_of_tri (by norm_num) (by linarith [hc.1]) (by linarith) (by linarith [hc.1]) (by
          linarith [hc.1]) (by linarith [hc.2])⟩
    · intro c hc
      have hc' : (qrToQ qr2 : ℝ) ≤ c ∧ c ≤ (qrToQ qr252 : ℝ) := by simpa [qr2_val, qr252_val] using
        hc
      have hmem := memVec6_of_checkQR box98_s4 y1 2 c y4 (63 / 25) 2
        qr2 qr2 qr2 qr2 qr252 qr2 qr252 qr2 qr252 qr252 qr252 qr2 (by decide)
        hy1q h2q hc' hy4q h252q h2q
      have hp := hs4 (vec6 y1 2 c y4 (63 / 25) 2) hmem (fun _ h => by cases h)
      simpa [dirtyDerivTarget, vec6, ha98] using hp
  have hle4 := hmono_y3 ⟨le_refl _, by norm_num⟩ hy3 hy3.1
  have hs5 := eulerTaum_pos_of_sub252 a98 c98 cyZero box98_s5 tree98_s5
    (checkSub252_sound (b := box98_s5) (by decide)) cert98_s5
  have hmem5 := memVec6_of_checkQR box98_s5 y1 2 2 y4 (63 / 25) 2
    qr2 qr2 qr2 qr2 qr252 qr2 qr252 qr2 qr2 qr252 qr252 qr2 (by decide)
    hy1q h2q h2q hy4q h252q h2q
  have hpos5 := hs5 (vec6 y1 2 2 y4 (63 / 25) 2) hmem5
  have hcy0 : ∀ i : Fin 6, (qrToQ (cyZero i) : ℝ) = 0 := fun i => by
    fin_cases i <;> (dsimp [cyZero, vec6]; simp only [qrToQ_def]; norm_num)
  simp only [eulerTaumTarget, vec6, ha98, hc98, hcy0, mul_zero, Finset.sum_const_zero, add_zero]
    at hpos5
  have hlit1 : (0.453 : ℝ) = 453 / 1000 := by norm_num
  have hlit2 : (0.777 : ℝ) / 2 = 777 / 2000 := by norm_num
  have hlit0 : (0.0 : ℝ) = 0 := by norm_num
  rw [hlit1, hlit2, hlit0]
  linarith

theorem nliLp_3862621143_side : lpIneqProp "3862621143 side" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "3862621143 side" ∈ lpIneqIds)]
  exact lpW0Flat56_3862621143_side

/-! ## 4. W0 Theorem 2: `4667071578` (`lpIneqStatement_086`) -/

theorem lpW0Flat56_4667071578 : lpIneqStatement_086 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have h20 : (2.0 : ℝ) = 2 := by norm_num
  have h252 : (2.52 : ℝ) = 63 / 25 := by norm_num
  rw [h20, h252] at hy1 hy2 hy3 hy4 hy5 hy6
  have hy1q : (qrToQ qr2 : ℝ) ≤ y1 ∧ y1 ≤ (qrToQ qr252 : ℝ) := by simpa [qr2_val, qr252_val] using
    hy1
  have hy4q : (qrToQ qr2 : ℝ) ≤ y4 ∧ y4 ≤ (qrToQ qr252 : ℝ) := by simpa [qr2_val, qr252_val] using
    hy4
  have h252q : (qrToQ qr252 : ℝ) ≤ (63 / 25 : ℝ) ∧ (63 / 25 : ℝ) ≤ (qrToQ qr252 : ℝ) := by
    rw [qr252_val]
    exact ⟨le_rfl, le_rfl⟩
  have h2q : (qrToQ qr2 : ℝ) ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ (qrToQ qr2 : ℝ) := by
    rw [qr2_val]
    exact ⟨le_rfl, le_rfl⟩
  have ha86 : (qrToQ a86 : ℝ) = -(507 / 1000 : ℝ) := by
    unfold a86; simp only [qrToQ_def]; norm_num [qrToQ_def]
  have hc86 : (qrToQ c86 : ℝ) = 181 / 250 := by
    unfold c86; simp only [qrToQ_def]; norm_num [qrToQ_def]
  have hs1 := cleanDeriv_pos_of_treeExt 1 false a86 box86_s1 [] tree86_s1 cert86_s1
  have hmono_y5_any : ∀ a1 a2 a3 a4 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) →
      (2 ≤ a3 ∧ a3 ≤ 63 / 25) → (2 ≤ a4 ∧ a4 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) →
      MonotoneOn (fun c => taum a1 a2 a3 a4 c a6 + (-(507 / 1000 : ℝ)) * dihY a1 a2 a3 a4 c a6)
        (Set.Icc 2 (63 / 25)) := by
    intro a1 a2 a3 a4 a6 ha1 ha2 ha3 ha4 ha6
    refine taumCombo_monoOn_y5 (-(507 / 1000 : ℝ)) a1 a2 a3 a4 2 (63 / 25) a6
      (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num) ?_ ?_
    · intro c hc
      exact ⟨deltaY_pos_of_252 ha1 ha2 ha3 ha4 hc ha6,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by
          linarith [hc.1]) (by linarith [hc.1])⟩
    · intro c hc
      have ha1q : (qrToQ qr2 : ℝ) ≤ a1 ∧ a1 ≤ (qrToQ qr252 : ℝ) := by simpa [qr2_val, qr252_val]
        using ha1
      have ha2q : (qrToQ qr2 : ℝ) ≤ a2 ∧ a2 ≤ (qrToQ qr252 : ℝ) := by simpa [qr2_val, qr252_val]
        using ha2
      have ha3q : (qrToQ qr2 : ℝ) ≤ a3 ∧ a3 ≤ (qrToQ qr252 : ℝ) := by simpa [qr2_val, qr252_val]
        using ha3
      have ha4q : (qrToQ qr2 : ℝ) ≤ a4 ∧ a4 ≤ (qrToQ qr252 : ℝ) := by simpa [qr2_val, qr252_val]
        using ha4
      have ha6q : (qrToQ qr2 : ℝ) ≤ a6 ∧ a6 ≤ (qrToQ qr252 : ℝ) := by simpa [qr2_val, qr252_val]
        using ha6
      have hcq : (qrToQ qr2 : ℝ) ≤ c ∧ c ≤ (qrToQ qr252 : ℝ) := by
        rw [qr2_val, qr252_val]; exact ⟨le_of_lt hc.1, le_of_lt hc.2⟩
      have hmem := memVec6_of_checkQR box86_s1 a1 a2 a3 a4 c a6
        qr2 qr2 qr2 qr2 qr2 qr2 qr252 qr252 qr252 qr252 qr252 qr252 (by decide)
        ha1q ha2q ha3q ha4q hcq ha6q
      have hp := hs1 (vec6 a1 a2 a3 a4 c a6) hmem (fun _ h => by cases h)
      simpa [cleanDerivTarget, vec6, ha86] using hp
  have hle1a := hmono_y5_any y1 y2 y3 y4 y6 hy1 hy2 hy3 hy4 hy6 ⟨le_refl _, by norm_num⟩ hy5 hy5.1
  have hle1b : taum y1 y2 y3 y4 2 2 + (-(507 / 1000 : ℝ)) * dihY y1 y2 y3 y4 2 2 ≤
      taum y1 y2 y3 y4 2 y6 + (-(507 / 1000 : ℝ)) * dihY y1 y2 y3 y4 2 y6 := by
    rw [taumCombo_wing _ y1 y2 y3 y4 2 2, taumCombo_wing _ y1 y2 y3 y4 2 y6]
    exact hmono_y5_any y1 y3 y2 y4 2 hy1 hy3 hy2 hy4 ⟨le_refl _, by norm_num⟩ ⟨le_refl _, by
      norm_num⟩ hy6 hy6.1
  have hsub2 := checkSub252_sound (b := box86_s2) (by decide)
  have hs2 := dirtyDeriv_pos_of_treeExt 1 false a86 box86_s2 [] tree86_s2
    (fun x hx => ⟨by linarith [(hsub2 x hx 0).1], by linarith [(hsub2 x hx 1).1], by linarith
      [(hsub2 x hx 2).1]⟩) cert86_s2
  have hmono_y2_any : ∀ a1 a3 a4 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → (2 ≤ a4 ∧ a4 ≤ 63 / 25) →
      MonotoneOn (fun c => taum a1 c a3 a4 2 2 + (-(507 / 1000 : ℝ)) * dihY a1 c a3 a4 2 2) (Set.Icc
        2 (63 / 25)) := by
    intro a1 a3 a4 ha1 ha3 ha4
    refine taumCombo_monoOn_y2 (-(507 / 1000 : ℝ)) a1 2 (63 / 25) a3 a4 2 2
      (by linarith) (by linarith) (by norm_num) ?_ ?_
    · intro c hc
      exact ⟨deltaY_pos_of_252 ha1 hc ha3 ha4 ⟨le_refl _, by norm_num⟩ ⟨le_refl _, by norm_num⟩,
        upsX_pos_of_tri (by linarith [hc.1]) (by linarith) (by linarith) (by linarith [hc.1]) (by
          linarith [hc.2]) (by linarith [hc.1]),
        upsX_pos_of_tri (by linarith) (by linarith [hc.1]) (by norm_num) (by linarith [hc.1]) (by
          linarith [hc.1]) (by linarith [hc.2])⟩
    · intro c hc
      have ha1q : (qrToQ qr2 : ℝ) ≤ a1 ∧ a1 ≤ (qrToQ qr252 : ℝ) := by simpa [qr2_val, qr252_val]
        using ha1
      have hcq : (qrToQ qr2 : ℝ) ≤ c ∧ c ≤ (qrToQ qr252 : ℝ) := by simpa [qr2_val, qr252_val] using
        hc
      have ha3q : (qrToQ qr2 : ℝ) ≤ a3 ∧ a3 ≤ (qrToQ qr252 : ℝ) := by simpa [qr2_val, qr252_val]
        using ha3
      have ha4q : (qrToQ qr2 : ℝ) ≤ a4 ∧ a4 ≤ (qrToQ qr252 : ℝ) := by simpa [qr2_val, qr252_val]
        using ha4
      have hmem := memVec6_of_checkQR box86_s2 a1 c a3 a4 2 2
        qr2 qr2 qr2 qr2 qr2 qr2 qr252 qr252 qr252 qr252 qr2 qr2 (by decide)
        ha1q hcq ha3q ha4q h2q h2q
      have hp := hs2 (vec6 a1 c a3 a4 2 2) hmem (fun _ h => by cases h)
      simpa [dirtyDerivTarget, vec6, ha86] using hp
  have hle2a := hmono_y2_any y1 y3 y4 hy1 hy3 hy4 ⟨le_refl _, by norm_num⟩ hy2 hy2.1
  have hle2b : taum y1 2 2 y4 2 2 + (-(507 / 1000 : ℝ)) * dihY y1 2 2 y4 2 2 ≤
      taum y1 2 y3 y4 2 2 + (-(507 / 1000 : ℝ)) * dihY y1 2 y3 y4 2 2 := by
    rw [taumCombo_wing _ y1 2 2 y4 2 2, taumCombo_wing _ y1 2 y3 y4 2 2]
    exact hmono_y2_any y1 2 y4 hy1 ⟨le_refl _, by norm_num⟩ hy4 ⟨le_refl _, by norm_num⟩ hy3 hy3.1
  have hs3 := cleanDeriv_pos_of_treeExt 0 true a86 box86_s3 [] tree86_s3 cert86_s3
  have hanti_y4 : AntitoneOn (fun c => taum y1 2 2 c 2 2 + (-(507 / 1000 : ℝ)) * dihY y1 2 2 c 2 2)
      (Set.Icc 2 (63 / 25)) := by
    refine taumCombo_antiOn_y4 (-(507 / 1000 : ℝ)) y1 2 2 2 (63 / 25) 2 2
      (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · intro c hc
      exact ⟨deltaY_pos_of_252 hy1 ⟨le_refl _, by norm_num⟩ ⟨le_refl _, by norm_num⟩ hc ⟨le_refl _,
        by norm_num⟩ ⟨le_refl _, by norm_num⟩,
        upsX_pos_of_tri (by norm_num) (by norm_num) (by linarith [hc.1]) (by linarith [hc.2]) (by
          linarith [hc.1]) (by linarith [hc.1])⟩
    · intro c hc
      have hcq : (qrToQ qr2 : ℝ) ≤ c ∧ c ≤ (qrToQ qr252 : ℝ) := by
        rw [qr2_val, qr252_val]; exact ⟨le_of_lt hc.1, le_of_lt hc.2⟩
      have hmem := memVec6_of_checkQR box86_s3 y1 2 2 c 2 2
        qr2 qr2 qr2 qr2 qr2 qr2 qr252 qr2 qr2 qr252 qr2 qr2 (by decide)
        hy1q h2q h2q hcq h2q h2q
      have hp := hs3 (vec6 y1 2 2 c 2 2) hmem (fun _ h => by cases h)
      simp [cleanDerivTarget, vec6, ha86] at hp
      linarith
  have hle3 := hanti_y4 hy4 ⟨by norm_num, le_refl _⟩ hy4.2
  have hs4 := eulerTaum_pos_of_sub252 a86 c86 cyZero86 box86_s4 tree86_s4
    (checkSub252_sound (b := box86_s4) (by decide)) cert86_s4
  have hmem4 := memVec6_of_checkQR box86_s4 y1 2 2 (63 / 25) 2 2
    qr2 qr2 qr2 qr252 qr2 qr2 qr252 qr2 qr2 qr252 qr2 qr2 (by decide)
    hy1q h2q h2q h252q h2q h2q
  have hpos4 := hs4 (vec6 y1 2 2 (63 / 25) 2 2) hmem4
  have hcy0 : ∀ i : Fin 6, (qrToQ (cyZero86 i) : ℝ) = 0 := fun i => by
    fin_cases i <;> (dsimp [cyZero86, vec6]; simp only [qrToQ_def]; norm_num)
  simp only [eulerTaumTarget, vec6, ha86, hc86, hcy0, mul_zero, Finset.sum_const_zero, add_zero]
    at hpos4
  have hlit1 : (0.507 : ℝ) = 507 / 1000 := by norm_num
  have hlit2 : (0.724 : ℝ) = 181 / 250 := by norm_num
  have hlit0 : (0.0 : ℝ) = 0 := by norm_num
  rw [hlit1, hlit2, hlit0]
  linarith

theorem nliLp_4667071578 : lpIneqProp "4667071578" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "4667071578" ∈ lpIneqIds)]
  exact lpW0Flat56_4667071578

/-! ## 5. W0 Theorems 3–5: `181212899_1/3/5` (`lpIneqStatement_{048,046,044}`) -/

theorem lpW0Flat56_181212899_1 : lpIneqStatement_048 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have h20 : (2.0 : ℝ) = 2 := by norm_num
  have h252 : (2.52 : ℝ) = 63 / 25 := by norm_num
  rw [h20, h252] at hy1 hy2 hy3 hy6
  rw [h252] at hy4 hy5
  have hs8hi := sqrt8_le_hi
  have hy4_hi : y4 ≤ (2828427124747 : ℝ) / 1000000000000 := le_trans hy4.2 hs8hi
  have hy5_hi : y5 ≤ (2828427124747 : ℝ) / 1000000000000 := le_trans hy5.2 hs8hi
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  set L : ℝ := (5687 / 2500 : ℝ) +
    ((133 / 500 : ℝ) * y1 + (-(57 / 100 : ℝ)) * y2 + (-(59 / 200 : ℝ)) * y3 +
     (149 / 200 : ℝ) * y4 + (-(77 / 200 : ℝ)) * y5 + (-(67 / 250 : ℝ)) * y6)
  have hpos_cert : 0 < cosElimTarget 0 false (5687 / 2500)
      (vec6 (133 / 500) (-(57 / 100)) (-(59 / 200)) (149 / 200) (-(77 / 200)) (-(67 / 250)))
      (3 / 200000000000) x := by
    have hrun : ∀ (Lc0 : OxI.QR) (Ly : Fin 6 → OxI.QR) (rem : OxI.QR) (b : CBox6) (t :
      LpTreeL2Plus),
        (qrToQ Lc0 : ℝ) = 5687 / 2500 →
        (fun i => (qrToQ (Ly i) : ℝ)) = vec6 (133 / 500) (-(57 / 100)) (-(59 / 200)) (149 / 200)
          (-(77 / 200)) (-(67 / 250)) →
        (qrToQ rem : ℝ) = 3 / 200000000000 →
        checkLpTreeAnalytic [.cosElim 0 false Lc0 Ly rem] none [] b t = true →
        (tBox b).mem x →
        0 < cosElimTarget 0 false (5687 / 2500)
          (vec6 (133 / 500) (-(57 / 100)) (-(59 / 200)) (149 / 200) (-(77 / 200)) (-(67 / 250)))
          (3 / 200000000000) x := by
      intro Lc0 Ly rem b t hLc hLy hRm hchk hmem
      have hp := cosElim_pos_of_analytic 0 false Lc0 Ly rem none b [] t hchk x hmem (fun _ h => by
        cases h) trivial
      rwa [hLc, hLy, hRm] at hp
    have hLy_cast : ∀ (Ly : Fin 6 → OxI.QR),
        Ly = vec6 ⟨133, 499⟩ ⟨-57, 99⟩ ⟨-59, 199⟩ ⟨149, 199⟩ ⟨-77, 199⟩ ⟨-67, 249⟩ →
        (fun i => (qrToQ (Ly i) : ℝ)) = vec6 (133 / 500) (-(57 / 100)) (-(59 / 200)) (149 / 200)
          (-(77 / 200)) (-(67 / 250)) := by
      intro Ly h; subst h; funext i
      fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
    have hLc_cast : (qrToQ ⟨5687, 2499⟩ : ℝ) = 5687 / 2500 := by
      simp only [qrToQ_def]; norm_num
    have hRm_cast : (qrToQ ⟨3, 199999999999⟩ : ℝ) = 3 / 200000000000 := by
      simp only [qrToQ_def]; norm_num
    have hb1q : (qrToQ qr2 : ℝ) ≤ y1 ∧ y1 ≤ (qrToQ qr252 : ℝ) := by simpa [qr2_val, qr252_val] using
      hy1
    have hb2q : (qrToQ qr2 : ℝ) ≤ y2 ∧ y2 ≤ (qrToQ qr252 : ℝ) := by simpa [qr2_val, qr252_val] using
      hy2
    have hb3q : (qrToQ qr2 : ℝ) ≤ y3 ∧ y3 ≤ (qrToQ qr252 : ℝ) := by simpa [qr2_val, qr252_val] using
      hy3
    have hb4q : (qrToQ qr252 : ℝ) ≤ y4 ∧ y4 ≤ (qrToQ qrS8Hi : ℝ) := by
      rw [qr252_val, qrS8Hi_val]; exact ⟨hy4.1, hy4_hi⟩
    have hb5q : (qrToQ qr252 : ℝ) ≤ y5 ∧ y5 ≤ (qrToQ qrS8Hi : ℝ) := by
      rw [qr252_val, qrS8Hi_val]; exact ⟨hy5.1, hy5_hi⟩
    have hb6q : (qrToQ qr2 : ℝ) ≤ y6 ∧ y6 ≤ (qrToQ qr252 : ℝ) := by simpa [qr2_val, qr252_val] using
      hy6
    by_cases c0 : y1 ≤ 113 / 50
    · have hb1l : (qrToQ qr2 : ℝ) ≤ y1 ∧ y1 ≤ (qrToQ qr113 : ℝ) := by
        rw [qr2_val, qr113_val]; exact ⟨hy1.1, c0⟩
      by_cases c1 : y2 ≤ 113 / 50
      · have hb2l : (qrToQ qr2 : ℝ) ≤ y2 ∧ y2 ≤ (qrToQ qr113 : ℝ) := by
          rw [qr2_val, qr113_val]; exact ⟨hy2.1, c1⟩
        by_cases c5 : y6 ≤ 113 / 50
        · have hb6l : (qrToQ qr2 : ℝ) ≤ y6 ∧ y6 ≤ (qrToQ qr113 : ℝ) := by
            rw [qr2_val, qr113_val]; exact ⟨hy6.1, c5⟩
          by_cases c2 : y3 ≤ 113 / 50
          · exact hrun Lc0_48_s0 Ly_48_s0 rem_48_s0 box48_s0 tree48_s0 hLc_cast (hLy_cast _ rfl)
              hRm_cast cert48_s0
                (memVec6_of_checkQR box48_s0 y1 y2 y3 y4 y5 y6
                  qr2 qr2 qr2 qr252 qr252 qr2 qr113 qr113 qr113 qrS8Hi qrS8Hi qr113 (by decide)
                  hb1l hb2l (by rw [qr2_val, qr113_val]; exact ⟨hy3.1, c2⟩) hb4q hb5q hb6l)
          · exact hrun Lc0_48_s1 Ly_48_s1 rem_48_s1 box48_s1 tree48_s1 hLc_cast (hLy_cast _ rfl)
              hRm_cast cert48_s1
                (memVec6_of_checkQR box48_s1 y1 y2 y3 y4 y5 y6
                  qr2 qr2 qr113 qr252 qr252 qr2 qr113 qr113 qr252 qrS8Hi qrS8Hi qr113 (by decide)
                  hb1l hb2l (by rw [qr113_val, qr252_val]; exact ⟨le_of_not_ge c2, hy3.2⟩) hb4q hb5q
                    hb6l)
        · exact hrun Lc0_48_s2 Ly_48_s2 rem_48_s2 box48_s2 tree48_s2 hLc_cast (hLy_cast _ rfl)
            hRm_cast cert48_s2
              (memVec6_of_checkQR box48_s2 y1 y2 y3 y4 y5 y6
                qr2 qr2 qr2 qr252 qr252 qr113 qr113 qr113 qr252 qrS8Hi qrS8Hi qr252 (by decide)
                hb1l hb2l hb3q hb4q hb5q (by rw [qr113_val, qr252_val]; exact ⟨le_of_not_ge c5,
                  hy6.2⟩))
      · exact hrun Lc0_48_s3 Ly_48_s3 rem_48_s3 box48_s3 tree48_s3 hLc_cast (hLy_cast _ rfl)
          hRm_cast cert48_s3
            (memVec6_of_checkQR box48_s3 y1 y2 y3 y4 y5 y6
              qr2 qr113 qr2 qr252 qr252 qr2 qr113 qr252 qr252 qrS8Hi qrS8Hi qr252 (by decide)
              hb1l (by rw [qr113_val, qr252_val]; exact ⟨le_of_not_ge c1, hy2.2⟩)
              hb3q hb4q hb5q hb6q)
    · have hb1u : (qrToQ qr113 : ℝ) ≤ y1 ∧ y1 ≤ (qrToQ qr252 : ℝ) := by
        rw [qr113_val, qr252_val]; exact ⟨le_of_not_ge c0, hy1.2⟩
      by_cases c1 : y2 ≤ 113 / 50
      · have hb2l : (qrToQ qr2 : ℝ) ≤ y2 ∧ y2 ≤ (qrToQ qr113 : ℝ) := by
          rw [qr2_val, qr113_val]; exact ⟨hy2.1, c1⟩
        by_cases c5 : y6 ≤ 113 / 50
        · exact hrun Lc0_48_s4 Ly_48_s4 rem_48_s4 box48_s4 tree48_s4 hLc_cast (hLy_cast _ rfl)
            hRm_cast cert48_s4
              (memVec6_of_checkQR box48_s4 y1 y2 y3 y4 y5 y6
                qr113 qr2 qr2 qr252 qr252 qr2 qr252 qr113 qr252 qrS8Hi qrS8Hi qr113 (by decide)
                hb1u hb2l hb3q hb4q hb5q (by rw [qr2_val, qr113_val]; exact ⟨hy6.1, c5⟩))
        · exact hrun Lc0_48_s5 Ly_48_s5 rem_48_s5 box48_s5 tree48_s5 hLc_cast (hLy_cast _ rfl)
            hRm_cast cert48_s5
              (memVec6_of_checkQR box48_s5 y1 y2 y3 y4 y5 y6
                qr113 qr2 qr2 qr252 qr252 qr113 qr252 qr113 qr252 qrS8Hi qrS8Hi qr252 (by decide)
                hb1u hb2l hb3q hb4q hb5q (by rw [qr113_val, qr252_val]; exact ⟨le_of_not_ge c5,
                  hy6.2⟩))
      · exact hrun Lc0_48_s6 Ly_48_s6 rem_48_s6 box48_s6 tree48_s6 hLc_cast (hLy_cast _ rfl)
          hRm_cast cert48_s6
            (memVec6_of_checkQR box48_s6 y1 y2 y3 y4 y5 y6
              qr113 qr113 qr2 qr252 qr252 qr2 qr252 qr252 qr252 qrS8Hi qrS8Hi qr252 (by decide)
              hb1u (by rw [qr113_val, qr252_val]; exact ⟨le_of_not_ge c1, hy2.2⟩)
              hb3q hb4q hb5q hb6q)
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hL_lo : (74 / 100 : ℝ) ≤ L := by dsimp only [L]; linarith
  have hL_hi : L ≤ (182 / 100 : ℝ) := by dsimp only [L]; linarith
  have hL_abs : |L - Real.pi / 2| ≤ 832 / 1000 := by rw [abs_le]; constructor <;> linarith
  have hrem_ok : |L - Real.pi / 2| ^ 13 / 6227020800 ≤ 3 / 200000000000 := by
    have hpow : |L - Real.pi / 2| ^ 13 ≤ (832 / 1000 : ℝ) ^ 13 :=
      pow_le_pow_left₀ (abs_nonneg _) hL_abs 13
    have hnum : (832 / 1000 : ℝ) ^ 13 / 6227020800 ≤ 3 / 200000000000 := by norm_num
    linarith
  have hcert_eq : (negSinPoly11 (L - Real.pi / 2) - 3 / 200000000000) *
      (Real.sqrt (upsX (y1 * y1) (y2 * y2) (y6 * y6)) * Real.sqrt (upsX (y1 * y1) (y3 * y3) (y5 *
        y5))) -
      deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
      cosElimTarget 0 false (5687 / 2500)
        (vec6 (133 / 500) (-(57 / 100)) (-(59 / 200)) (149 / 200) (-(77 / 200)) (-(67 / 250)))
        (3 / 200000000000) x := by
    unfold cosElimTarget
    simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Fin.sum_univ_six, x, vec6]
    have hL_eq : (5687 / 2500 : ℝ) +
        (y1 * (133 / 500) + y2 * -(57 / 100) + y3 * -(59 / 200) +
         y4 * (149 / 200) + y5 * -(77 / 200) + y6 * -(67 / 250)) = L := by dsimp only [L]; ring
    rw [hL_eq]
  have hgt := dihY_gt_of_cosElim (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6 := y6)
    (L := L) (rem := 3 / 200000000000)
    (by linarith) (deltaY_pos_of_s8 hy1 hy2 hy3 hy4 hy5 hy6)
    (upsX_pos_of_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by
      linarith))
    (upsX_pos_of_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by
      linarith))
    (by linarith) (by linarith) hrem_ok (by rw [hcert_eq]; exact hpos_cert)
  have hl0 : (0.0 : ℝ) = 0 := by norm_num
  have hl1 : (1.448 : ℝ) = 1448 / 1000 := by norm_num
  have hl2 : (0.266 : ℝ) = 133 / 500 := by norm_num
  have hl3 : (0.295 : ℝ) = 59 / 200 := by norm_num
  have hl4 : (0.57 : ℝ) = 57 / 100 := by norm_num
  have hl5 : (0.745 : ℝ) = 149 / 200 := by norm_num
  have hl6 : (0.268 : ℝ) = 67 / 250 := by norm_num
  have hl7 : (0.385 : ℝ) = 77 / 200 := by norm_num
  rw [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, h20, h252]
  dsimp only [L] at hgt
  linarith

theorem nliLp_181212899_1 : lpIneqProp "181212899 1" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "181212899 1" ∈ lpIneqIds)]
  exact lpW0Flat56_181212899_1

theorem lpW0Flat56_181212899_3 : lpIneqStatement_046 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hy4eq : y4 = sqrt8 := le_antisymm hy4.2 hy4.1
  subst hy4eq
  have h252_le_s8 : (2.52 : ℝ) ≤ sqrt8 := by
    have := lo_le_sqrt8; norm_num at this ⊢; linarith
  exact lpW0Flat56_181212899_1 y1 y2 y3 sqrt8 y5 y6 hy1 hy2 hy3 ⟨h252_le_s8, le_refl _⟩ hy5 hy6

theorem nliLp_181212899_3 : lpIneqProp "181212899 3" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "181212899 3" ∈ lpIneqIds)]
  exact lpW0Flat56_181212899_3

theorem lpW0Flat56_181212899_5 : lpIneqStatement_044 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hy4eq : y4 = (2.52 : ℝ) := le_antisymm hy4.2 hy4.1
  subst hy4eq
  have h252_le_s8 : (2.52 : ℝ) ≤ sqrt8 := by
    have := lo_le_sqrt8; norm_num at this ⊢; linarith
  exact lpW0Flat56_181212899_1 y1 y2 y3 (2.52 : ℝ) y5 y6 hy1 hy2 hy3 ⟨le_refl _, h252_le_s8⟩ hy5 hy6


end Kepler.Nli.Backport3
