/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Local.PentHexDirect.Analytic1A
public import LeanPool.Kepler.Text.Local.PentHexDirect.FastJet3Sound
public import LeanPool.Kepler.Text.Local.PentHexDirect.Shards.Cert1BQStd
public import LeanPool.Kepler.Text.Local.PentHexDirect.Shards.Cert1BQCut

/-!
# Analytic1B

Kepler.Text.Local.PentHexDirect.Analytic1B

  Analytic Bridge for `lagNum1` / `lagNum1Y5` (`cDih = 33/200`) and the Unified `1B` Lagrange Bounds
  across `quad_diag`, `std4`, `quad_pro`, `std5`, `pent_diag`, `pent_pro`, and `std6`
  (`cDih = 33/200, r1 = -11/100`):
  - `ph_1BQStd_ge`     (`≥ 471/4000 = 0.11775`, `y4 ≥ 3`, `y5, y6 ∈ [2, 63/25]`)
  - `ph_1BQCut_ge`     (`≥ 267/2000 = 0.13350`, `y4 ≥ 301/100`, `y5 ∈ [2, 301/100]`, `y6 ∈ [63/25,
  301/100]`)
  - `ph_1BQCut_sym_ge` (`≥ 267/2000 = 0.13350`, `y4 ≥ 301/100`, `y5 ∈ [63/25, 301/100]`, `y6 ∈ [2,
  301/100]`)

  Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `LocalAuto*` imports.
-/

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ deltaXY)
open Kepler.Nli.Engines.LpCompact


private lemma qr_val_3_ph : (qrToQ ⟨(3 : Int), 0⟩ : ℝ) = 3 := by
  norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]

private lemma qr_val_208_ph : (qrToQ ⟨(52 : Int), 24⟩ : ℝ) = 52 / 25 := by
  norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]

private lemma qr_val_210_ph : (qrToQ ⟨(21 : Int), 9⟩ : ℝ) = 21 / 10 := by
  norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]

private lemma qr_val_212_ph : (qrToQ ⟨(53 : Int), 24⟩ : ℝ) = 53 / 25 := by
  norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]

private lemma qr_val_220_ph : (qrToQ ⟨(11 : Int), 4⟩ : ℝ) = 11 / 5 := by
  norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]

private lemma qr_val_222_ph : (qrToQ ⟨(111 : Int), 49⟩ : ℝ) = 111 / 50 := by
  norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]

private lemma qr_val_224_ph : (qrToQ ⟨(56 : Int), 24⟩ : ℝ) = 56 / 25 := by
  norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]

private lemma qr_val_226_ph : (qrToQ ⟨(113 : Int), 49⟩ : ℝ) = 113 / 50 := by
  norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]

private lemma qr_val_230_ph : (qrToQ ⟨(23 : Int), 9⟩ : ℝ) = 23 / 10 := by
  norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]

private lemma qr_val_236_ph : (qrToQ ⟨(59 : Int), 24⟩ : ℝ) = 59 / 25 := by
  norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]

private lemma qr_val_240_ph : (qrToQ ⟨(12 : Int), 4⟩ : ℝ) = 12 / 5 := by
  norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]

private lemma qr_val_243_ph : (qrToQ ⟨(243 : Int), 99⟩ : ℝ) = 243 / 100 := by
  norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]

private lemma qr_val_264_ph : (qrToQ ⟨(66 : Int), 24⟩ : ℝ) = 66 / 25 := by
  norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]

/-- Certified `num1 > 0` for `cDih = 33/200`, `y4 ∈ [3, 3.01]`, `y5, y6 ∈ [2, 3.01]`. -/
theorem ph_lagNum1_pos {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 3 ≤ y4 ∧ y4 ≤ 301 / 100) (h5 : 2 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 2 ≤ y6 ∧ y6 ≤ 301 / 100) :
    0 < num1 ((1 / 2 : ℝ) * rho y1 + 33 / 200) ((1 / 2 : ℝ) * rho y2 - 33 / 200)
      ((1 / 2 : ℝ) * rho y3 - 33 / 200) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
  have hmain : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (3 ≤ a4 ∧ a4 ≤ 301 / 100) → (2 ≤ a5 ∧ a5 ≤ 301 / 100) → (2 ≤ a6 ∧ a6 ≤ 301 / 100) → a2 ≤ a3 →
      0 < num1 ((1 / 2 : ℝ) * rho a1 + 33 / 200) ((1 / 2 : ℝ) * rho a2 - 33 / 200)
        ((1 / 2 : ℝ) * rho a3 - 33 / 200) (xrr a2 a3 a4) (xrr a1 a3 a5) (xrr a1 a2 a6) := by
    intro a1 a2 a3 a4 a5 a6 ha1 ha2 ha3 ha4 ha5 ha6 h23
    let x : Fin 6 → ℝ := ![a1, a2, a3, a4, a5, a6]
    have hx : (tBox boxPhLagNum1).mem x := mem_tBox_of_6_ph
      (by simpa [boxPhLagNum1, vec6_0_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
      (by simpa [boxPhLagNum1, vec6_1_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
      (by simpa [boxPhLagNum1, vec6_2_ph, qr_val_2_ph, qr_val_252_ph, x] using ha3)
      (by simpa [boxPhLagNum1, vec6_3_ph, qr_val_3_ph, qr_val_301_ph, x] using ha4)
      (by simpa [boxPhLagNum1, vec6_4_ph, qr_val_2_ph, qr_val_301_ph, x] using ha5)
      (by simpa [boxPhLagNum1, vec6_5_ph, qr_val_2_ph, qr_val_301_ph, x] using ha6)
    have hres := lagNum1Direct_pos_ph (qrToQ (mkQ 33 200) : ℝ) (siPackQR56 (mkQ 33 200))
      (V2Sound.siMem_packQR56 (mkQ 33 200)) boxPhLagNum1 [(1, 2)] treePhLagNum1 certPhLagNum1 x hx
      (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h23)
    have hcd : (qrToQ (mkQ 33 200) : ℝ) = 33 / 200 := by norm_num [mkQ, qrToQ,
      Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    simpa only [lagrangeNum1Target5, hcd, x, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] using hres
  rcases le_total y2 y3 with h23 | h32
  · exact hmain y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h23
  · have hsw := hmain y1 y3 y2 y4 y6 y5 h1 h3 h2 h4 h6 h5 h32
    rw [show xrr y3 y2 y4 = xrr y2 y3 y4 by unfold xrr; ring] at hsw
    have hnum_sym : num1 ((1 / 2 : ℝ) * rho y1 + 33 / 200) ((1 / 2 : ℝ) * rho y3 - 33 / 200)
        ((1 / 2 : ℝ) * rho y2 - 33 / 200) (xrr y2 y3 y4) (xrr y1 y2 y6) (xrr y1 y3 y5) =
        num1 ((1 / 2 : ℝ) * rho y1 + 33 / 200) ((1 / 2 : ℝ) * rho y2 - 33 / 200)
        ((1 / 2 : ℝ) * rho y3 - 33 / 200) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
      unfold num1
      ring
    linarith

/-- Derivative of `lagrangeF56` in `y5`. -/
private lemma lagrangeF56_hasDerivAt_y5 {y1 y2 y3 y4 y6 t : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 y4 t y6)
    (hu : 0 < upsX (y3 * y3) (y1 * y1) (t * t)) :
    HasDerivAt (fun s => lagrangeF56 y1 y2 y3 y4 s y6)
      (2 * t * (y2 * y3 ^ 2 * y1 ^ 2 / 64) *
        num1 ((1 / 2 : ℝ) * rho y2 - 33 / 200) ((1 / 2 : ℝ) * rho y3 - 33 / 200)
          ((1 / 2 : ℝ) * rho y1 + 33 / 200) (xrr y1 y3 t) (xrr y1 y2 y6) (xrr y2 y3 y4) /
        (Real.sqrt (deltaY y2 y3 y1 t y6 y4) * upsX (y3 * y3) (y1 * y1) (t * t))) t := by
  set e1 := (1 / 2 : ℝ) * rho y1 + 33 / 200
  set e2 := (1 / 2 : ℝ) * rho y2 - 33 / 200
  set e3 := (1 / 2 : ℝ) * rho y3 - 33 / 200
  set cst := -(1 / 2 : ℝ) * (Real.pi + sol0) - (11 / 100 : ℝ) * (2 * y1 - y2 - y3)
  have hFeq : ∀ s : ℝ, lagrangeF56 y1 y2 y3 y4 s y6 =
      e2 * dihY y2 y3 y1 s y6 y4 + e3 * dihY y3 y1 y2 y6 y4 s + e1 * dihY y1 y2 y3 y4 s y6 + cst :=
        fun s => by
    unfold lagrangeF56 lagrangeFGen5; rw [taum_eq_rho_dihY]; dsimp only [e1, e2, e3, cst]; ring
  have hd' : 0 < deltaY y2 y3 y1 t y6 y4 := by unfold deltaY at hd ⊢; rw [g4d_deltaX_p231564]; exact
    hd
  have h := (weightedDih_hasDerivAt_y4_5 e2 e3 e1 y2 y3 y1 t y6 y4 hy2 hy3 hy1 hd' hu).add_const cst
  rw [show xrr y3 y1 t = xrr y1 y3 t by unfold xrr; ring, show xrr y2 y1 y6 = xrr y1 y2 y6 by
    unfold xrr
    ring] at h
  rwa [show (fun s => e2 * dihY y2 y3 y1 s y6 y4 + e3 * dihY y3 y1 y2 y6 y4 s + e1 * dihY y1 y2 y3
    y4 s y6 + cst) =
    fun s => lagrangeF56 y1 y2 y3 y4 s y6 from funext fun s => (hFeq s).symm] at h

/-- Monotonicity of `lagrangeF56` in `y5` from positivity of `lagrangeNum1Y5Target5 (33/200)`. -/
private lemma lagrangeF56_mono_y5 {y1 y2 y3 y4 p q y6 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0 < p) (hpq : p ≤ q)
    (hd : ∀ t ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 y4 t y6)
    (hu : ∀ t ∈ Set.Icc p q, 0 < upsX (y3 * y3) (y1 * y1) (t * t))
    (hnum : ∀ t ∈ Set.Icc p q, 0 < num1 ((1 / 2 : ℝ) * rho y2 - 33 / 200) ((1 / 2 : ℝ) * rho y3 - 33
      / 200)
      ((1 / 2 : ℝ) * rho y1 + 33 / 200) (xrr y1 y3 t) (xrr y1 y2 y6) (xrr y2 y3 y4)) :
    lagrangeF56 y1 y2 y3 y4 p y6 ≤ lagrangeF56 y1 y2 y3 y4 q y6 := by
  have hderiv := fun t ht => lagrangeF56_hasDerivAt_y5 hy1 hy2 hy3 (hd t ht) (hu t ht)
  exact monotoneOn_of_deriv_nonneg (convex_Icc p q) (fun t ht => (hderiv t
    ht).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) (fun t ht
      => by
      have htc := interior_subset ht; rw [(hderiv t htc).deriv]
      have hd' : 0 < deltaY y2 y3 y1 t y6 y4 := by
        unfold deltaY at hd ⊢
        rw [g4d_deltaX_p231564]
        exact hd t htc
      have : 0 < t := lt_of_lt_of_le hp htc.1
      have : 0 < Real.sqrt (deltaY y2 y3 y1 t y6 y4) := Real.sqrt_pos.mpr hd'
      have := hu t htc; have := hnum t htc; positivity) ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq

/-- Antitonicity of `lagrangeF56` in `y5` from negativity of `lagrangeNum1Y5Target5 (33/200)`. -/
private lemma lagrangeF56_anti_y5 {y1 y2 y3 y4 p q y6 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0 < p) (hpq : p ≤ q)
    (hd : ∀ t ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 y4 t y6)
    (hu : ∀ t ∈ Set.Icc p q, 0 < upsX (y3 * y3) (y1 * y1) (t * t))
    (hnum : ∀ t ∈ Set.Icc p q, num1 ((1 / 2 : ℝ) * rho y2 - 33 / 200) ((1 / 2 : ℝ) * rho y3 - 33 /
      200)
      ((1 / 2 : ℝ) * rho y1 + 33 / 200) (xrr y1 y3 t) (xrr y1 y2 y6) (xrr y2 y3 y4) < 0) :
    lagrangeF56 y1 y2 y3 y4 q y6 ≤ lagrangeF56 y1 y2 y3 y4 p y6 := by
  have hderiv := fun t ht => (lagrangeF56_hasDerivAt_y5 hy1 hy2 hy3 (hd t ht) (hu t ht)).neg
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc p q) (fun t ht => (hderiv t
    ht).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) (fun t ht
      => by
      have htc := interior_subset ht; rw [(hderiv t htc).deriv]
      have hd' : 0 < deltaY y2 y3 y1 t y6 y4 := by
        unfold deltaY at hd ⊢
        rw [g4d_deltaX_p231564]
        exact hd t htc
      have : 0 < t := lt_of_lt_of_le hp htc.1
      have : 0 < Real.sqrt (deltaY y2 y3 y1 t y6 y4) := Real.sqrt_pos.mpr hd'
      have := hu t htc
      have hpos : 0 < -(num1 ((1 / 2 : ℝ) * rho y2 - 33 / 200) ((1 / 2 : ℝ) * rho y3 - 33 / 200)
        ((1 / 2 : ℝ) * rho y1 + 33 / 200) (xrr y1 y3 t) (xrr y1 y2 y6) (xrr y2 y3 y4)) := by
          linarith [hnum t htc]
      have hneg_eq : -(2 * t * (y2 * y3 ^ 2 * y1 ^ 2 / 64) *
          num1 ((1 / 2 : ℝ) * rho y2 - 33 / 200) ((1 / 2 : ℝ) * rho y3 - 33 / 200)
            ((1 / 2 : ℝ) * rho y1 + 33 / 200) (xrr y1 y3 t) (xrr y1 y2 y6) (xrr y2 y3 y4) /
          (Real.sqrt (deltaY y2 y3 y1 t y6 y4) * upsX (y3 * y3) (y1 * y1) (t * t))) =
        2 * t * (y2 * y3 ^ 2 * y1 ^ 2 / 64) *
          (-(num1 ((1 / 2 : ℝ) * rho y2 - 33 / 200) ((1 / 2 : ℝ) * rho y3 - 33 / 200)
            ((1 / 2 : ℝ) * rho y1 + 33 / 200) (xrr y1 y3 t) (xrr y1 y2 y6) (xrr y2 y3 y4))) /
          (Real.sqrt (deltaY y2 y3 y1 t y6 y4) * upsX (y3 * y3) (y1 * y1) (t * t)) := by ring
      rw [hneg_eq]; positivity) ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq
  dsimp only [Pi.neg_apply] at hmono; linarith

private lemma ph_lagNum1_y5_eval {box : CBox6} {tree : LpTreeL2Plus} {y1 y2 y3 y4 y5 y6 : ℝ}
    (hmem : (tBox box).mem ![y1, y2, y3, y4, y5, y6])
    (hchk : checkPhTreeDirect [evPhLagNum1Y5] [] box tree = true) :
    0 < num1 ((1 / 2 : ℝ) * rho y2 - 33 / 200) ((1 / 2 : ℝ) * rho y3 - 33 / 200)
      ((1 / 2 : ℝ) * rho y1 + 33 / 200) (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4) := by
  have hres := lagNum1Y5Direct_pos_ph (qrToQ (mkQ 33 200) : ℝ) (siPackQR56 (mkQ 33 200))
    (V2Sound.siMem_packQR56 (mkQ 33 200)) box [] tree hchk ![y1, y2, y3, y4, y5, y6] hmem (by simp)
  have hcd : (qrToQ (mkQ 33 200) : ℝ) = 33 / 200 := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  simpa only [lagrangeNum1Y5Target5, hcd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] using hres

private lemma ph_lagNum1_y5_neg_eval {box : CBox6} {tree : LpTreeL2Plus} {y1 y2 y3 y4 y5 y6 : ℝ}
    (hmem : (tBox box).mem ![y1, y2, y3, y4, y5, y6])
    (hchk : checkPhTreeDirect [evPhLagNum1Y5Neg] [] box tree = true) :
    num1 ((1 / 2 : ℝ) * rho y2 - 33 / 200) ((1 / 2 : ℝ) * rho y3 - 33 / 200)
      ((1 / 2 : ℝ) * rho y1 + 33 / 200) (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4) < 0 := by
  have hres := lagNum1Y5NegDirect_pos_ph (qrToQ (mkQ 33 200) : ℝ) (siPackQR56 (mkQ 33 200))
    (V2Sound.siMem_packQR56 (mkQ 33 200)) box [] tree hchk ![y1, y2, y3, y4, y5, y6] hmem (by simp)
  have hcd : (qrToQ (mkQ 33 200) : ℝ) = 33 / 200 := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  simpa only [lagrangeNum1Y5Target5, hcd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] using hres

private lemma ph_1B_box_ok {box : CBox6} {l0 h0' d4_qr l4 h4' l5 h5' : OxI.QR}
    {d1lo d1hi d4val d5lo d5hi d6lo d6hi y1 y2 y3 y5 y6 : ℝ}
    (hb : box.lo 0 = l0 ∧ box.hi 0 = h0' ∧ box.lo 1 = ⟨2, 0⟩ ∧ box.hi 1 = ⟨63, 24⟩ ∧
      box.lo 2 = ⟨2, 0⟩ ∧ box.hi 2 = ⟨63, 24⟩ ∧ box.lo 3 = d4_qr ∧ box.hi 3 = d4_qr ∧
      box.lo 4 = l4 ∧ box.hi 4 = h4' ∧ box.lo 5 = l5 ∧ box.hi 5 = h5')
    (hl0 : (qrToQ l0 : ℝ) = d1lo) (hh0 : (qrToQ h0' : ℝ) = d1hi) (hd1_bd : 2 ≤ d1lo ∧ d1hi ≤ 63 /
      25)
    (hd4 : (qrToQ d4_qr : ℝ) = d4val) (hd4_bd : 3 ≤ d4val ∧ d4val ≤ 301 / 100)
    (hl4 : (qrToQ l4 : ℝ) = d5lo) (hh4 : (qrToQ h4' : ℝ) = d5hi)
    (hl5 : (qrToQ l5 : ℝ) = d6lo) (hh5 : (qrToQ h5' : ℝ) = d6hi)
    (hd5_bd : 2 ≤ d5lo ∧ d5hi ≤ 301 / 100) (hd6_bd : 2 ≤ d6lo ∧ d6hi ≤ 301 / 100)
    (h1 : d1lo ≤ y1 ∧ y1 ≤ d1hi) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : d5lo ≤ y5 ∧ y5 ≤ d5hi) (h6 : d6lo ≤ y6 ∧ y6 ≤ d6hi) :
    (tBox box).mem ![y1, y2, y3, d4val, y5, y6] ∧
    (∀ z, (tBox box).mem z → ∀ i : Fin 6, 0 < z i) ∧
    (∀ z, (tBox box).mem z → 0 < upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5)) ∧
    (∀ z, (tBox box).mem z → 0 < upsX (z 1 * z 1) (z 2 * z 2) (z 3 * z 3)) ∧
    (∀ z, (tBox box).mem z → 0 < upsX (z 0 * z 0) (z 2 * z 2) (z 4 * z 4)) ∧
    (∀ z, (tBox box).mem z → 0 < twoEulerAY (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)) := by
  rcases hb with ⟨rl0, rh0, l1, h1', l2, h2', l3, h3', rl4, rh4, rl5, rh5⟩
  have hmem : ∀ z, (tBox box).mem z → (2 ≤ z 0 ∧ z 0 ≤ 63 / 25) ∧ (2 ≤ z 1 ∧ z 1 ≤ 63 / 25) ∧
      (2 ≤ z 2 ∧ z 2 ≤ 63 / 25) ∧ (z 3 = d4val) ∧ (d5lo ≤ z 4 ∧ z 4 ≤ d5hi) ∧ (d6lo ≤ z 5 ∧ z 5 ≤
        d6hi) := fun z hz => by
    have c0 := mem_tBox_coord_ph hz 0; have c1 := mem_tBox_coord_ph hz 1; have c2 :=
      mem_tBox_coord_ph hz 2
    have c3 := mem_tBox_coord_ph hz 3; have c4 := mem_tBox_coord_ph hz 4; have c5 :=
      mem_tBox_coord_ph hz 5
    rw [rl0, rh0, hl0, hh0] at c0; rw [l1, h1', qr_val_2_ph, qr_val_252_ph] at c1
    rw [l2, h2', qr_val_2_ph, qr_val_252_ph] at c2; rw [l3, h3', hd4] at c3
    rw [rl4, rh4, hl4, hh4] at c4; rw [rl5, rh5, hl5, hh5] at c5
    exact ⟨⟨by linarith, by linarith⟩, c1, c2, le_antisymm c3.2 c3.1, c4, c5⟩
  refine ⟨mem_tBox_of_6_ph (by simpa [rl0, rh0, hl0, hh0] using h1)
      (by simpa [l1, h1', qr_val_2_ph, qr_val_252_ph] using h2) (by simpa [l2, h2', qr_val_2_ph,
        qr_val_252_ph] using h3)
      (by simp [l3, h3', hd4]) (by simpa [rl4, rh4, hl4, hh4] using h5) (by simpa [rl5, rh5, hl5,
          hh5] using h6),
    fun z hz i => by obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hmem z hz; fin_cases i <;> dsimp <;>
      linarith,
    fun z hz => by obtain ⟨a0, a1, _, _, _, a5⟩ := hmem z hz; exact upsX_pos_of_pent_face a0 a1 ⟨by
      linarith, by linarith⟩,
    fun z hz => by obtain ⟨_, a1, a2, a3, _, _⟩ := hmem z hz; exact upsX_pos_of_pent_face a1 a2 ⟨by
      linarith, by linarith⟩,
    fun z hz => by obtain ⟨a0, _, a2, _, a4, _⟩ := hmem z hz; exact upsX_pos_of_pent_face a0 a2 ⟨by
      linarith, by linarith⟩,
    fun z hz => by
      obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hmem z hz
      exact twoEulerAY_pos_of_pent_ear a0 a1 a2
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩⟩

private lemma ph_1B_cut_D0 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100) :
    0 < deltaY y1 y2 y3 (301 / 100) y5 y6 := by
  rw [show deltaY y1 y2 y3 (301 / 100) y5 y6 = deltaY y2 y3 y1 y5 y6 (301 / 100) by
    unfold deltaY deltaX
    ring]
  exact deltaY_pos_1AMid_full_ph h2 h3 h1 h5 h6 ⟨by norm_num, le_rfl⟩

/-! ## 1. Unified 5-Band `1BQStd` Bound (`y4 ≥ 3, y5, y6 ∈ [2, 63/25]`) -/

private lemma ph_1BQStd_eval4 {box : CBox6} {l0 h0' d5_qr l5 h5' : OxI.QR}
    {d1lo d1hi d5pin d6lo d6hi y1 y2 y3 y6 : ℝ} {tree : LpTreeL2Plus}
    (hb : box.lo 0 = l0 ∧ box.hi 0 = h0' ∧ box.lo 1 = ⟨2, 0⟩ ∧ box.hi 1 = ⟨63, 24⟩ ∧
      box.lo 2 = ⟨2, 0⟩ ∧ box.hi 2 = ⟨63, 24⟩ ∧ box.lo 3 = ⟨3, 0⟩ ∧ box.hi 3 = ⟨3, 0⟩ ∧
      box.lo 4 = d5_qr ∧ box.hi 4 = d5_qr ∧ box.lo 5 = l5 ∧ box.hi 5 = h5')
    (hl0 : (qrToQ l0 : ℝ) = d1lo) (hh0 : (qrToQ h0' : ℝ) = d1hi) (hd1_bd : 2 ≤ d1lo ∧ d1hi ≤ 63 /
      25)
    (hd5 : (qrToQ d5_qr : ℝ) = d5pin) (hd5_bd : 2 ≤ d5pin ∧ d5pin ≤ 63 / 25)
    (hl5 : (qrToQ l5 : ℝ) = d6lo) (hh5 : (qrToQ h5' : ℝ) = d6hi) (hd6_bd : 2 ≤ d6lo ∧ d6hi ≤ 63 /
      25)
    (ha3 : (mkSBox56 box).a.a3 = false) (ha4 : (mkSBox56 box).a.a4 = false)
    (hchk : checkPhTree4 true [evPh4At1BQStdPin4] [] box tree = true)
    (h1 : d1lo ≤ y1 ∧ y1 ≤ d1hi) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h6 : d6lo ≤ y6 ∧ y6 ≤ d6hi) :
    (471 / 4000 : ℝ) ≤ lagrangeF56 y1 y2 y3 3 d5pin y6 := by
  obtain ⟨hx, hpos, hu1, hu2, hu3, hea⟩ := ph_1B_box_ok hb hl0 hh0 hd1_bd qr_val_3_ph ⟨le_rfl, by
    norm_num⟩
    hd5 hd5 hl5 hh5 ⟨hd5_bd.1, by linarith⟩ ⟨hd6_bd.1, by linarith⟩ h1 h2 h3 ⟨le_rfl, le_rfl⟩ h6
  have hres := lagrange4_1BQCutSP_pos_j4 (mkQ 33 200) (mkQ (-11) 100) (mkQ (-471) 4000)
    cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQStd
    ph_siMem_halfSubLag ph_siMem_twoDihLag (V2Sound.siMem_packQR56 _) (ph_siMem_c0EffLagPh _)
    box ha3 ha4 [] tree hpos hu1 hu2 hu3 hea hchk ![y1, y2, y3, 3, d5pin, y6] hx (by simp)
  have hcd : (qrToQ (mkQ 33 200) : ℝ) = 33 / 200 := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hr1 : (qrToQ (mkQ (-11) 100) : ℝ) = -(11 / 100 : ℝ) := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hc0 : (qrToQ (mkQ (-471) 4000) : ℝ) = -(471 / 4000 : ℝ) := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  simp only [hcd, hr1, hc0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
  unfold lagrangeF56; linarith

private lemma ph_1BQStd_eval5_nosym {box : CBox6} {l0 h0' l4 h4' l5 h5' : OxI.QR}
    {d1lo d1hi d5lo d5hi d6lo d6hi y1 y2 y3 y5 y6 : ℝ} {tree : LpTreeL2Plus}
    (hb : box.lo 0 = l0 ∧ box.hi 0 = h0' ∧ box.lo 1 = ⟨2, 0⟩ ∧ box.hi 1 = ⟨63, 24⟩ ∧
      box.lo 2 = ⟨2, 0⟩ ∧ box.hi 2 = ⟨63, 24⟩ ∧ box.lo 3 = ⟨3, 0⟩ ∧ box.hi 3 = ⟨3, 0⟩ ∧
      box.lo 4 = l4 ∧ box.hi 4 = h4' ∧ box.lo 5 = l5 ∧ box.hi 5 = h5')
    (hl0 : (qrToQ l0 : ℝ) = d1lo) (hh0 : (qrToQ h0' : ℝ) = d1hi) (hd1_bd : 2 ≤ d1lo ∧ d1hi ≤ 63 /
      25)
    (hl4 : (qrToQ l4 : ℝ) = d5lo) (hh4 : (qrToQ h4' : ℝ) = d5hi) (hd5_bd : 2 ≤ d5lo ∧ d5hi ≤ 63 /
      25)
    (hl5 : (qrToQ l5 : ℝ) = d6lo) (hh5 : (qrToQ h5' : ℝ) = d6hi) (hd6_bd : 2 ≤ d6lo ∧ d6hi ≤ 63 /
      25)
    (ha3 : (mkSBox56 box).a.a3 = false)
    (hchk : checkPhTree5 [evPh5At1BQStd] [] box tree = true)
    (h1 : d1lo ≤ y1 ∧ y1 ≤ d1hi) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : d5lo ≤ y5 ∧ y5 ≤ d5hi) (h6 : d6lo ≤ y6 ∧ y6 ≤ d6hi) :
    (471 / 4000 : ℝ) ≤ lagrangeF56 y1 y2 y3 3 y5 y6 := by
  obtain ⟨hx, hpos, hu1, hu2, hu3, hea⟩ := ph_1B_box_ok hb hl0 hh0 hd1_bd qr_val_3_ph ⟨le_rfl, by
    norm_num⟩
    hl4 hh4 hl5 hh5 ⟨hd5_bd.1, by linarith⟩ ⟨hd6_bd.1, by linarith⟩ h1 h2 h3 h5 h6
  have hres := lagrange5_pos_j5 (mkQ 33 200) (mkQ (-11) 100) (mkQ (-471) 4000)
    cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQStd
    ph_siMem_halfSubLag ph_siMem_twoDihLag (V2Sound.siMem_packQR56 _) (ph_siMem_c0EffLagPh _)
    box ha3 [] tree hpos hu1 hu2 hu3 hea hchk ![y1, y2, y3, 3, y5, y6] hx (by simp)
  have hcd : (qrToQ (mkQ 33 200) : ℝ) = 33 / 200 := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hr1 : (qrToQ (mkQ (-11) 100) : ℝ) = -(11 / 100 : ℝ) := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hc0 : (qrToQ (mkQ (-471) 4000) : ℝ) = -(471 / 4000 : ℝ) := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  simp only [hcd, hr1, hc0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
  unfold lagrangeF56; linarith

private lemma ph_1BQStd_eval5_sym {box : CBox6} {l0 h0' ls hs : OxI.QR}
    {d1lo d1hi dlo dhi y1 y2 y3 y5 y6 : ℝ} {tree : LpTreeL2Plus}
    (hb : box.lo 0 = l0 ∧ box.hi 0 = h0' ∧ box.lo 1 = ⟨2, 0⟩ ∧ box.hi 1 = ⟨63, 24⟩ ∧
      box.lo 2 = ⟨2, 0⟩ ∧ box.hi 2 = ⟨63, 24⟩ ∧ box.lo 3 = ⟨3, 0⟩ ∧ box.hi 3 = ⟨3, 0⟩ ∧
      box.lo 4 = ls ∧ box.hi 4 = hs ∧ box.lo 5 = ls ∧ box.hi 5 = hs)
    (hl0 : (qrToQ l0 : ℝ) = d1lo) (hh0 : (qrToQ h0' : ℝ) = d1hi) (hd1_bd : 2 ≤ d1lo ∧ d1hi ≤ 63 /
      25)
    (hls : (qrToQ ls : ℝ) = dlo) (hhs : (qrToQ hs : ℝ) = dhi) (hds_bd : 2 ≤ dlo ∧ dhi ≤ 63 / 25)
    (ha3 : (mkSBox56 box).a.a3 = false)
    (hchk : checkPhTree5 [evPh5At1BQStd] [(1, 2)] box tree = true)
    (h1 : d1lo ≤ y1 ∧ y1 ≤ d1hi) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : dlo ≤ y5 ∧ y5 ≤ dhi) (h6 : dlo ≤ y6 ∧ y6 ≤ dhi) :
    (471 / 4000 : ℝ) ≤ lagrangeF56 y1 y2 y3 3 y5 y6 := by
  have go : ∀ a2 a3 a5 a6, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (dlo ≤ a5 ∧ a5 ≤ dhi) → (dlo ≤ a6 ∧ a6 ≤ dhi) → a2 ≤ a3 →
      (471 / 4000 : ℝ) ≤ lagrangeF56 y1 a2 a3 3 a5 a6 := fun a2 a3 a5 a6 ha2 ha3' ha5 ha6 h23 => by
    obtain ⟨hx, hpos, hu1, hu2, hu3, hea⟩ := ph_1B_box_ok hb hl0 hh0 hd1_bd qr_val_3_ph ⟨le_rfl, by
      norm_num⟩
      hls hhs hls hhs ⟨hds_bd.1, by linarith⟩ ⟨hds_bd.1, by linarith⟩ h1 ha2 ha3' ha5 ha6
    have hres := lagrange5_pos_j5 (mkQ 33 200) (mkQ (-11) 100) (mkQ (-471) 4000)
      cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQStd
      ph_siMem_halfSubLag ph_siMem_twoDihLag (V2Sound.siMem_packQR56 _) (ph_siMem_c0EffLagPh _)
      box ha3 [(1, 2)] tree hpos hu1 hu2 hu3 hea hchk ![y1, a2, a3, 3, a5, a6] hx
      (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h23)
    have hcd : (qrToQ (mkQ 33 200) : ℝ) = 33 / 200 := by norm_num [mkQ, qrToQ,
      Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    have hr1 : (qrToQ (mkQ (-11) 100) : ℝ) = -(11 / 100 : ℝ) := by norm_num [mkQ, qrToQ,
      Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    have hc0 : (qrToQ (mkQ (-471) 4000) : ℝ) = -(471 / 4000 : ℝ) := by norm_num [mkQ, qrToQ,
      Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    simp only [hcd, hr1, hc0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
    unfold lagrangeF56; linarith
  rcases le_total y2 y3 with h23 | h32
  · exact go y2 y3 y5 y6 h2 h3 h5 h6 h23
  · rw [lagrangeF56_swap23]; exact go y3 y2 y6 y5 h3 h2 h6 h5 h32

/-- Generic increasing-`y5` band (`Bands 1 & 2`): for `y6 ≥ c`, `d/dy5 > 0` pins `y5 = 2`. -/
private lemma ph_1BQStd_band_inc {boxD boxP boxR : CBox6} {l0 h0' lc : OxI.QR}
    {treeD treeP treeR : LpTreeL2Plus} {d1lo d1hi c y1 y2 y3 y5 y6 : ℝ}
    (hbD : boxD.lo 0 = l0 ∧ boxD.hi 0 = h0' ∧ boxD.lo 1 = ⟨2, 0⟩ ∧ boxD.hi 1 = ⟨63, 24⟩ ∧
      boxD.lo 2 = ⟨2, 0⟩ ∧ boxD.hi 2 = ⟨63, 24⟩ ∧ boxD.lo 3 = ⟨3, 0⟩ ∧ boxD.hi 3 = ⟨3, 0⟩ ∧
      boxD.lo 4 = ⟨2, 0⟩ ∧ boxD.hi 4 = ⟨63, 24⟩ ∧ boxD.lo 5 = lc ∧ boxD.hi 5 = ⟨63, 24⟩)
    (hbP : boxP.lo 0 = l0 ∧ boxP.hi 0 = h0' ∧ boxP.lo 1 = ⟨2, 0⟩ ∧ boxP.hi 1 = ⟨63, 24⟩ ∧
      boxP.lo 2 = ⟨2, 0⟩ ∧ boxP.hi 2 = ⟨63, 24⟩ ∧ boxP.lo 3 = ⟨3, 0⟩ ∧ boxP.hi 3 = ⟨3, 0⟩ ∧
      boxP.lo 4 = ⟨2, 0⟩ ∧ boxP.hi 4 = ⟨2, 0⟩ ∧ boxP.lo 5 = lc ∧ boxP.hi 5 = ⟨63, 24⟩)
    (hbR : boxR.lo 0 = l0 ∧ boxR.hi 0 = h0' ∧ boxR.lo 1 = ⟨2, 0⟩ ∧ boxR.hi 1 = ⟨63, 24⟩ ∧
      boxR.lo 2 = ⟨2, 0⟩ ∧ boxR.hi 2 = ⟨63, 24⟩ ∧ boxR.lo 3 = ⟨3, 0⟩ ∧ boxR.hi 3 = ⟨3, 0⟩ ∧
      boxR.lo 4 = ⟨2, 0⟩ ∧ boxR.hi 4 = lc ∧ boxR.lo 5 = ⟨2, 0⟩ ∧ boxR.hi 5 = lc)
    (hl0 : (qrToQ l0 : ℝ) = d1lo) (hh0 : (qrToQ h0' : ℝ) = d1hi) (hd1_bd : 2 ≤ d1lo ∧ d1hi ≤ 63 /
      25)
    (hlc : (qrToQ lc : ℝ) = c) (hc_bd : 2 ≤ c ∧ c ≤ 63 / 25)
    (ha3P : (mkSBox56 boxP).a.a3 = false) (ha4P : (mkSBox56 boxP).a.a4 = false) (ha3R : (mkSBox56
      boxR).a.a3 = false)
    (hchkD : checkPhTreeDirect [evPhLagNum1Y5] [] boxD treeD = true)
    (hchkP : checkPhTree4 true [evPh4At1BQStdPin4] [] boxP treeP = true)
    (hchkR : checkPhTree5 [evPh5At1BQStd] [(1, 2)] boxR treeR = true)
    (h1 : d1lo ≤ y1 ∧ y1 ≤ d1hi) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    (471 / 4000 : ℝ) ≤ lagrangeF56 y1 y2 y3 3 y5 y6 := by
  have h1' : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨by linarith, by linarith⟩
  have hpin : ∀ a2 a3 a5 a6, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (2 ≤ a5 ∧ a5 ≤ 63 / 25) → (c ≤ a6 ∧ a6 ≤ 63 / 25) →
      (471 / 4000 : ℝ) ≤ lagrangeF56 y1 a2 a3 3 a5 a6 := fun a2 a3 a5 a6 ha2 ha3' ha5 ha6 => by
    have hbase := ph_1BQStd_eval4 hbP hl0 hh0 hd1_bd qr_val_2_ph ⟨le_rfl, by norm_num⟩ hlc
      qr_val_252_ph ⟨hc_bd.1, le_rfl⟩ ha3P ha4P hchkP h1 ha2 ha3' ha6
    rcases hbD with ⟨dl0, dh0, dl1, dh1, dl2, dh2, dl3, dh3, dl4, dh4, dl5, dh5⟩
    have hmono := lagrangeF56_mono_y5 (y4 := 3) (by linarith) (by linarith) (by linarith) (by
      norm_num) ha5.1
      (fun t ht => deltaY_pos_1AEar_full_ph h1' ha2 ha3' ⟨by norm_num, by norm_num⟩ ⟨ht.1, le_trans
        ht.2 ha5.2⟩ ⟨by linarith, ha6.2⟩)
      (fun t ht => upsX_pos_of_pent_face ha3' h1' ⟨ht.1, by linarith [ht.2, ha5.2]⟩)
      (fun t ht => ph_lagNum1_y5_eval (mem_tBox_of_6_ph
        (by simpa [dl0, dh0, hl0, hh0] using h1) (by simpa [dl1, dh1, qr_val_2_ph, qr_val_252_ph]
          using ha2)
        (by simpa [dl2, dh2, qr_val_2_ph, qr_val_252_ph] using ha3') (by simp [dl3, dh3,
          qr_val_3_ph])
        (by simpa [dl4, dh4, qr_val_2_ph, qr_val_252_ph] using ⟨ht.1, le_trans ht.2 ha5.2⟩)
        (by simpa [dl5, dh5, hlc, qr_val_252_ph] using ha6)) hchkD)
    linarith
  by_cases h6c : c ≤ y6
  · exact hpin y2 y3 y5 y6 h2 h3 h5 ⟨h6c, h6.2⟩
  · by_cases h5c : c ≤ y5
    · rw [lagrangeF56_swap23]; exact hpin y3 y2 y6 y5 h3 h2 h6 ⟨h5c, h5.2⟩
    · push Not at h6c h5c
      exact ph_1BQStd_eval5_sym hbR hl0 hh0 hd1_bd qr_val_2_ph hlc ⟨le_rfl, hc_bd.2⟩ ha3R hchkR h1
        h2 h3 ⟨h5.1, h5c.le⟩ ⟨h6.1, h6c.le⟩

/-- Generic decreasing-`y5` band (`Bands 4 & 5`): for `y6 ≤ c`, `d/dy5 < 0` pins `y5 = 63/25`. -/
private lemma ph_1BQStd_band_dec {boxD boxP boxR : CBox6} {l0 h0' hc : OxI.QR}
    {treeD treeP treeR : LpTreeL2Plus} {d1lo d1hi c y1 y2 y3 y5 y6 : ℝ}
    (hbD : boxD.lo 0 = l0 ∧ boxD.hi 0 = h0' ∧ boxD.lo 1 = ⟨2, 0⟩ ∧ boxD.hi 1 = ⟨63, 24⟩ ∧
      boxD.lo 2 = ⟨2, 0⟩ ∧ boxD.hi 2 = ⟨63, 24⟩ ∧ boxD.lo 3 = ⟨3, 0⟩ ∧ boxD.hi 3 = ⟨3, 0⟩ ∧
      boxD.lo 4 = ⟨2, 0⟩ ∧ boxD.hi 4 = ⟨63, 24⟩ ∧ boxD.lo 5 = ⟨2, 0⟩ ∧ boxD.hi 5 = hc)
    (hbP : boxP.lo 0 = l0 ∧ boxP.hi 0 = h0' ∧ boxP.lo 1 = ⟨2, 0⟩ ∧ boxP.hi 1 = ⟨63, 24⟩ ∧
      boxP.lo 2 = ⟨2, 0⟩ ∧ boxP.hi 2 = ⟨63, 24⟩ ∧ boxP.lo 3 = ⟨3, 0⟩ ∧ boxP.hi 3 = ⟨3, 0⟩ ∧
      boxP.lo 4 = ⟨63, 24⟩ ∧ boxP.hi 4 = ⟨63, 24⟩ ∧ boxP.lo 5 = ⟨2, 0⟩ ∧ boxP.hi 5 = hc)
    (hbR : boxR.lo 0 = l0 ∧ boxR.hi 0 = h0' ∧ boxR.lo 1 = ⟨2, 0⟩ ∧ boxR.hi 1 = ⟨63, 24⟩ ∧
      boxR.lo 2 = ⟨2, 0⟩ ∧ boxR.hi 2 = ⟨63, 24⟩ ∧ boxR.lo 3 = ⟨3, 0⟩ ∧ boxR.hi 3 = ⟨3, 0⟩ ∧
      boxR.lo 4 = hc ∧ boxR.hi 4 = ⟨63, 24⟩ ∧ boxR.lo 5 = hc ∧ boxR.hi 5 = ⟨63, 24⟩)
    (hl0 : (qrToQ l0 : ℝ) = d1lo) (hh0 : (qrToQ h0' : ℝ) = d1hi) (hd1_bd : 2 ≤ d1lo ∧ d1hi ≤ 63 /
      25)
    (hhc : (qrToQ hc : ℝ) = c) (hc_bd : 2 ≤ c ∧ c ≤ 63 / 25)
    (ha3P : (mkSBox56 boxP).a.a3 = false) (ha4P : (mkSBox56 boxP).a.a4 = false) (ha3R : (mkSBox56
      boxR).a.a3 = false)
    (hchkD : checkPhTreeDirect [evPhLagNum1Y5Neg] [] boxD treeD = true)
    (hchkP : checkPhTree4 true [evPh4At1BQStdPin4] [] boxP treeP = true)
    (hchkR : checkPhTree5 [evPh5At1BQStd] [(1, 2)] boxR treeR = true)
    (h1 : d1lo ≤ y1 ∧ y1 ≤ d1hi) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    (471 / 4000 : ℝ) ≤ lagrangeF56 y1 y2 y3 3 y5 y6 := by
  have h1' : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨by linarith, by linarith⟩
  have hpin : ∀ a2 a3 a5 a6, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (2 ≤ a5 ∧ a5 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ c) →
      (471 / 4000 : ℝ) ≤ lagrangeF56 y1 a2 a3 3 a5 a6 := fun a2 a3 a5 a6 ha2 ha3' ha5 ha6 => by
    have hbase := ph_1BQStd_eval4 hbP hl0 hh0 hd1_bd qr_val_252_ph ⟨by norm_num, le_rfl⟩ qr_val_2_ph
      hhc ⟨le_rfl, hc_bd.2⟩ ha3P ha4P hchkP h1 ha2 ha3' ha6
    rcases hbD with ⟨dl0, dh0, dl1, dh1, dl2, dh2, dl3, dh3, dl4, dh4, dl5, dh5⟩
    have hanti := lagrangeF56_anti_y5 (y4 := 3) (by linarith) (by linarith) (by linarith) (by
      linarith) ha5.2
      (fun t ht => deltaY_pos_1AEar_full_ph h1' ha2 ha3' ⟨by norm_num, by norm_num⟩ ⟨le_trans ha5.1
        ht.1, ht.2⟩ ⟨ha6.1, by linarith⟩)
      (fun t ht => upsX_pos_of_pent_face ha3' h1' ⟨le_trans ha5.1 ht.1, by linarith [ht.2]⟩)
      (fun t ht => ph_lagNum1_y5_neg_eval (mem_tBox_of_6_ph
        (by simpa [dl0, dh0, hl0, hh0] using h1) (by simpa [dl1, dh1, qr_val_2_ph, qr_val_252_ph]
          using ha2)
        (by simpa [dl2, dh2, qr_val_2_ph, qr_val_252_ph] using ha3') (by simp [dl3, dh3,
          qr_val_3_ph])
        (by simpa [dl4, dh4, qr_val_2_ph, qr_val_252_ph] using ⟨le_trans ha5.1 ht.1, ht.2⟩)
        (by simpa [dl5, dh5, qr_val_2_ph, hhc] using ha6)) hchkD)
    linarith
  by_cases h6c : y6 ≤ c
  · exact hpin y2 y3 y5 y6 h2 h3 h5 ⟨h6.1, h6c⟩
  · by_cases h5c : y5 ≤ c
    · rw [lagrangeF56_swap23]; exact hpin y3 y2 y6 y5 h3 h2 h6 ⟨h5.1, h5c⟩
    · push Not at h6c h5c
      exact ph_1BQStd_eval5_sym hbR hl0 hh0 hd1_bd hhc qr_val_252_ph ⟨hc_bd.1, le_rfl⟩ ha3R hchkR h1
        h2 h3 ⟨h5c.le, h5.2⟩ ⟨h6c.le, h6.2⟩

/-- Band 3 (`y1 ∈ [11/5, 23/10]`): both increasing (`y6 ≥ 59/25`) and decreasing (`y6 ≤ 52/25`)
wings. -/
private lemma ph_1BQStd_band3 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 11 / 5 ≤ y1 ∧ y1 ≤ 23 / 10) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    (471 / 4000 : ℝ) ≤ lagrangeF56 y1 y2 y3 3 y5 y6 := by
  have h1' : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨by linarith, by linarith⟩
  have hpinP : ∀ a2 a3 a5 a6, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (2 ≤ a5 ∧ a5 ≤ 63 / 25) → (59 / 25 ≤ a6 ∧ a6 ≤ 63 / 25) →
      (471 / 4000 : ℝ) ≤ lagrangeF56 y1 a2 a3 3 a5 a6 := fun a2 a3 a5 a6 ha2 ha3' ha5 ha6 => by
    have hbase := ph_1BQStd_eval4 (box := boxPh1BQStdB3Pin4P) (tree := treePh1BQStdB3Pin4P)
      (by simp [boxPh1BQStdB3Pin4P, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
        vec6_5_ph])
      qr_val_220_ph qr_val_230_ph ⟨by norm_num, by norm_num⟩ qr_val_2_ph ⟨le_rfl, by norm_num⟩
      qr_val_236_ph qr_val_252_ph ⟨by norm_num, le_rfl⟩ rfl rfl certPh1BQStdB3Pin4P h1 ha2 ha3' ha6
    have hmono := lagrangeF56_mono_y5 (y4 := 3) (by linarith) (by linarith) (by linarith) (by
      norm_num) ha5.1
      (fun t ht => deltaY_pos_1AEar_full_ph h1' ha2 ha3' ⟨by norm_num, by norm_num⟩ ⟨ht.1, le_trans
        ht.2 ha5.2⟩ ⟨by linarith, ha6.2⟩)
      (fun t ht => upsX_pos_of_pent_face ha3' h1' ⟨ht.1, by linarith [ht.2, ha5.2]⟩)
      (fun t ht => ph_lagNum1_y5_eval (mem_tBox_of_6_ph
        (by simpa [boxPhLagNum1Y5StdB3P, vec6_0_ph, qr_val_220_ph, qr_val_230_ph] using h1)
        (by simpa [boxPhLagNum1Y5StdB3P, vec6_1_ph, qr_val_2_ph, qr_val_252_ph] using ha2)
        (by simpa [boxPhLagNum1Y5StdB3P, vec6_2_ph, qr_val_2_ph, qr_val_252_ph] using ha3')
        (by simp [boxPhLagNum1Y5StdB3P, vec6_3_ph, qr_val_3_ph])
        (by simpa [boxPhLagNum1Y5StdB3P, vec6_4_ph, qr_val_2_ph, qr_val_252_ph] using ⟨ht.1,
          le_trans ht.2 ha5.2⟩)
        (by simpa [boxPhLagNum1Y5StdB3P, vec6_5_ph, qr_val_236_ph, qr_val_252_ph] using ha6))
          certPhLagNum1Y5StdB3P)
    linarith
  have hwingN : ∀ a2 a3 a5 a6, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (2 ≤ a5 ∧ a5 ≤ 59 / 25) → (2 ≤ a6 ∧ a6 ≤ 52 / 25) →
      (471 / 4000 : ℝ) ≤ lagrangeF56 y1 a2 a3 3 a5 a6 := fun a2 a3 a5 a6 ha2 ha3' ha5 ha6 => by
    by_cases h5n : a5 ≤ 113 / 50
    · have hbase := ph_1BQStd_eval4 (box := boxPh1BQStdB3Pin4N) (tree := treePh1BQStdB3Pin4N)
        (by simp [boxPh1BQStdB3Pin4N, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
          vec6_5_ph])
        qr_val_220_ph qr_val_230_ph ⟨by norm_num, by norm_num⟩ qr_val_226_ph ⟨by norm_num, by
          norm_num⟩
        qr_val_2_ph qr_val_208_ph ⟨le_rfl, by norm_num⟩ rfl rfl certPh1BQStdB3Pin4N h1 ha2 ha3' ha6
      have hanti := lagrangeF56_anti_y5 (y4 := 3) (by linarith) (by linarith) (by linarith) (by
        linarith) h5n
        (fun t ht => deltaY_pos_1AEar_full_ph h1' ha2 ha3' ⟨by norm_num, by norm_num⟩ ⟨le_trans
          ha5.1 ht.1, by linarith [ht.2]⟩ ⟨ha6.1, by linarith⟩)
        (fun t ht => upsX_pos_of_pent_face ha3' h1' ⟨le_trans ha5.1 ht.1, by linarith [ht.2]⟩)
        (fun t ht => ph_lagNum1_y5_neg_eval (mem_tBox_of_6_ph
          (by simpa [boxPhLagNum1Y5StdB3N, vec6_0_ph, qr_val_220_ph, qr_val_230_ph] using h1)
          (by simpa [boxPhLagNum1Y5StdB3N, vec6_1_ph, qr_val_2_ph, qr_val_252_ph] using ha2)
          (by simpa [boxPhLagNum1Y5StdB3N, vec6_2_ph, qr_val_2_ph, qr_val_252_ph] using ha3')
          (by simp [boxPhLagNum1Y5StdB3N, vec6_3_ph, qr_val_3_ph])
          (by simpa [boxPhLagNum1Y5StdB3N, vec6_4_ph, qr_val_2_ph, qr_val_226_ph] using ⟨le_trans
            ha5.1 ht.1, ht.2⟩)
          (by simpa [boxPhLagNum1Y5StdB3N, vec6_5_ph, qr_val_2_ph, qr_val_208_ph] using ha6))
            certPhLagNum1Y5StdB3N)
      linarith
    · push Not at h5n
      exact ph_1BQStd_eval5_nosym (box := boxPh1BQStdB3Rem5B) (tree := treePh1BQStdB3Rem5B)
        (by simp [boxPh1BQStdB3Rem5B, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
          vec6_5_ph])
        qr_val_220_ph qr_val_230_ph ⟨by norm_num, by norm_num⟩ qr_val_226_ph qr_val_236_ph ⟨by
          norm_num, by norm_num⟩
        qr_val_2_ph qr_val_208_ph ⟨le_rfl, by norm_num⟩ rfl certPh1BQStdB3Rem5B h1 ha2 ha3' ⟨h5n.le,
          ha5.2⟩ ha6
  by_cases h6hi : 59 / 25 ≤ y6
  · exact hpinP y2 y3 y5 y6 h2 h3 h5 ⟨h6hi, h6.2⟩
  · by_cases h5hi : 59 / 25 ≤ y5
    · rw [lagrangeF56_swap23]; exact hpinP y3 y2 y6 y5 h3 h2 h6 ⟨h5hi, h5.2⟩
    · push Not at h6hi h5hi
      by_cases h6lo : y6 ≤ 52 / 25
      · exact hwingN y2 y3 y5 y6 h2 h3 ⟨h5.1, h5hi.le⟩ ⟨h6.1, h6lo⟩
      · by_cases h5lo : y5 ≤ 52 / 25
        · rw [lagrangeF56_swap23]; exact hwingN y3 y2 y6 y5 h3 h2 ⟨h6.1, h6hi.le⟩ ⟨h5.1, h5lo⟩
        · push Not at h6lo h5lo
          exact ph_1BQStd_eval5_sym (box := boxPh1BQStdB3Rem5A) (tree := treePh1BQStdB3Rem5A)
            (by simp [boxPh1BQStdB3Rem5A, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
              vec6_5_ph])
            qr_val_220_ph qr_val_230_ph ⟨by norm_num, by norm_num⟩ qr_val_208_ph qr_val_236_ph ⟨by
              norm_num, by norm_num⟩
            rfl certPh1BQStdB3Rem5A h1 h2 h3 ⟨h5lo.le, h5hi.le⟩ ⟨h6lo.le, h6hi.le⟩

theorem ph_1BQStd_ge {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 3 ≤ y4) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    (471 / 4000 : ℝ) ≤ lagrangeF56 y1 y2 y3 y4 y5 y6 := by
  have hF0 : (471 / 4000 : ℝ) ≤ lagrangeF56 y1 y2 y3 3 y5 y6 := by
    by_cases hb1 : y1 ≤ 21 / 10
    · exact ph_1BQStd_band_inc (boxD := boxPhLagNum1Y5StdB1) (boxP := boxPh1BQStdB1Pin4) (boxR :=
      boxPh1BQStdB1Rem5)
        (treeD := treePhLagNum1Y5StdB1) (treeP := treePh1BQStdB1Pin4) (treeR := treePh1BQStdB1Rem5)
        (by simp [boxPhLagNum1Y5StdB1, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
          vec6_5_ph])
        (by simp [boxPh1BQStdB1Pin4, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
          vec6_5_ph])
        (by simp [boxPh1BQStdB1Rem5, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
          vec6_5_ph])
        qr_val_2_ph qr_val_210_ph ⟨le_rfl, by norm_num⟩ qr_val_212_ph ⟨by norm_num, by norm_num⟩
        rfl rfl rfl certPhLagNum1Y5StdB1 certPh1BQStdB1Pin4 certPh1BQStdB1Rem5 ⟨h1.1, hb1⟩ h2 h3 h5
          h6
    · push Not at hb1
      by_cases hb2 : y1 ≤ 11 / 5
      · exact ph_1BQStd_band_inc (boxD := boxPhLagNum1Y5StdB2) (boxP := boxPh1BQStdB2Pin4) (boxR :=
        boxPh1BQStdB2Rem5)
          (treeD := treePhLagNum1Y5StdB2) (treeP := treePh1BQStdB2Pin4) (treeR :=
            treePh1BQStdB2Rem5)
          (by simp [boxPhLagNum1Y5StdB2, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
            vec6_5_ph])
          (by simp [boxPh1BQStdB2Pin4, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
            vec6_5_ph])
          (by simp [boxPh1BQStdB2Rem5, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
            vec6_5_ph])
          qr_val_210_ph qr_val_220_ph ⟨by norm_num, by norm_num⟩ qr_val_224_ph ⟨by norm_num, by
            norm_num⟩
          rfl rfl rfl certPhLagNum1Y5StdB2 certPh1BQStdB2Pin4 certPh1BQStdB2Rem5 ⟨hb1.le, hb2⟩ h2 h3
            h5 h6
      · push Not at hb2
        by_cases hb3 : y1 ≤ 23 / 10
        · exact ph_1BQStd_band3 ⟨hb2.le, hb3⟩ h2 h3 h5 h6
        · push Not at hb3
          by_cases hb4 : y1 ≤ 12 / 5
          · exact ph_1BQStd_band_dec (boxD := boxPhLagNum1Y5StdB4) (boxP := boxPh1BQStdB4Pin4) (boxR
            := boxPh1BQStdB4Rem5)
              (treeD := treePhLagNum1Y5StdB4) (treeP := treePh1BQStdB4Pin4) (treeR :=
                treePh1BQStdB4Rem5)
              (by simp [boxPhLagNum1Y5StdB4, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
                vec6_5_ph])
              (by simp [boxPh1BQStdB4Pin4, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
                vec6_5_ph])
              (by simp [boxPh1BQStdB4Rem5, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
                vec6_5_ph])
              qr_val_230_ph qr_val_240_ph ⟨by norm_num, by norm_num⟩ qr_val_212_ph ⟨by norm_num, by
                norm_num⟩
              rfl rfl rfl certPhLagNum1Y5StdB4 certPh1BQStdB4Pin4 certPh1BQStdB4Rem5 ⟨hb3.le, hb4⟩
                h2 h3 h5 h6
          · push Not at hb4
            exact ph_1BQStd_band_dec (boxD := boxPhLagNum1Y5StdB5) (boxP := boxPh1BQStdB5Pin4) (boxR
              := boxPh1BQStdB5Rem5)
              (treeD := treePhLagNum1Y5StdB5) (treeP := treePh1BQStdB5Pin4) (treeR :=
                treePh1BQStdB5Rem5)
              (by simp [boxPhLagNum1Y5StdB5, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
                vec6_5_ph])
              (by simp [boxPh1BQStdB5Pin4, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
                vec6_5_ph])
              (by simp [boxPh1BQStdB5Rem5, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
                vec6_5_ph])
              qr_val_240_ph qr_val_252_ph ⟨by norm_num, le_rfl⟩ qr_val_222_ph ⟨by norm_num, by
                norm_num⟩
              rfl rfl rfl certPhLagNum1Y5StdB5 certPh1BQStdB5Pin4 certPh1BQStdB5Rem5 ⟨hb4.le, h1.2⟩
                h2 h3 h5 h6
  have hD0 : 0 < deltaY y1 y2 y3 3 y5 y6 :=
    deltaY_pos_1AEar_full_ph h1 h2 h3 ⟨by norm_num, by norm_num⟩ h5 h6
  exact lagrangeF56_ge_of_y4_lo h1 h2 h3 ⟨le_rfl, by norm_num⟩ h4 ⟨h5.1, by linarith⟩ ⟨h6.1, by
    linarith⟩ hD0 hD
    (ph_lagNum1_pos h1 h2 h3 ⟨le_rfl, by norm_num⟩ ⟨h5.1, by linarith⟩ ⟨h6.1, by linarith⟩) hF0 (by
      norm_num)

/-! ## 2. Unified `1BQCut` Bound (`y4 ≥ 301/100`) -/

/-- For `y1 ∈ [113/50, 63/25]`, `y5 = 2`, `y6 ∈ [63/25, 301/100]`: antitone in `y6` reduces to 3D
`y6 = 301/100`. -/
private lemma ph_1BQCut_sp_base3d {y1 y2 y3 y6 : ℝ}
    (h1 : 113 / 50 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100) :
    (267 / 2000 : ℝ) ≤ lagrangeF56 y1 y2 y3 (301 / 100) 2 y6 := by
  have h1' : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨by linarith, h1.2⟩
  obtain ⟨hx, hpos, hu1, hu2, hu3, hea⟩ := ph_1B_box_ok (box := boxPh1BQCutSP3D) (d4_qr := ⟨301,
    99⟩) (d4val := 301 / 100)
    (by simp [boxPh1BQCutSP3D, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph])
    qr_val_226_ph qr_val_252_ph ⟨by norm_num, le_rfl⟩ qr_val_301_ph ⟨by norm_num, le_rfl⟩
    qr_val_2_ph qr_val_2_ph qr_val_301_ph qr_val_301_ph ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    h1 h2 h3 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have hres := evPh3Lagrange_pos_j3 (siPackQR56 (mkQ 301 100)) (siPackQR56 (mkQ 2 1)) (siPackQR56
    (mkQ 301 100))
    (mkQ 33 200) (mkQ (-11) 100) (mkQ (-267) 2000)
    cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQCut
    ph_siMem_halfSubLag ph_siMem_twoDihLag (V2Sound.siMem_packQR56 _) (ph_siMem_c0EffLagPh _)
    boxPh1BQCutSP3D ⟨rfl, rfl, rfl⟩ rfl rfl rfl [] treePh1BQCutSP3D hpos hu1 hu2 hu3 hea
      certPh1BQCutSP3D
    ![y1, y2, y3, 301 / 100, 2, 301 / 100] hx (by simp)
  have hcd : (qrToQ (mkQ 33 200) : ℝ) = 33 / 200 := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hr1 : (qrToQ (mkQ (-11) 100) : ℝ) = -(11 / 100 : ℝ) := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hc0 : (qrToQ (mkQ (-267) 2000) : ℝ) = -(267 / 2000 : ℝ) := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  simp only [hcd, hr1, hc0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
  have h3d : (267 / 2000 : ℝ) ≤ lagrangeF56 y1 y2 y3 (301 / 100) 2 (301 / 100) := by
    unfold lagrangeF56
    linarith
  have hanti : lagrangeF56 y1 y2 y3 (301 / 100) 2 (301 / 100) ≤ lagrangeF56 y1 y2 y3 (301 / 100) 2
    y6 := by
    rw [← lagrangeF56_swap23 y1 y2 y3 (301 / 100) 2 (301 / 100), ← lagrangeF56_swap23 y1 y2 y3 (301
      / 100) 2 y6]
    exact lagrangeF56_anti_y5 (by linarith) (by linarith) (by linarith) (by linarith) h6.2
      (fun t ht => by
        rw [show deltaY y1 y3 y2 (301 / 100) t 2 = deltaY y1 y2 y3 (301 / 100) 2 t by
          unfold deltaY deltaX
          ring]
        exact ph_1B_cut_D0 h1' h2 h3 ⟨le_rfl, by norm_num⟩ ⟨le_trans h6.1 ht.1, ht.2⟩)
      (fun t ht => upsX_pos_of_pent_face h2 h1' ⟨by linarith [h6.1, ht.1], by linarith [ht.2]⟩)
      (fun t ht => ph_lagNum1_y5_neg_eval (mem_tBox_of_6_ph
        (by simpa [boxPhLagNum1Y5Cut3D, vec6_0_ph, qr_val_226_ph, qr_val_252_ph] using h1)
        (by simpa [boxPhLagNum1Y5Cut3D, vec6_1_ph, qr_val_2_ph, qr_val_252_ph] using h3)
        (by simpa [boxPhLagNum1Y5Cut3D, vec6_2_ph, qr_val_2_ph, qr_val_252_ph] using h2)
        (by simp [boxPhLagNum1Y5Cut3D, vec6_3_ph, qr_val_301_ph])
        (by simpa [boxPhLagNum1Y5Cut3D, vec6_4_ph, qr_val_252_ph, qr_val_301_ph] using ⟨le_trans
          h6.1 ht.1, ht.2⟩)
        (by simp [boxPhLagNum1Y5Cut3D, vec6_5_ph, qr_val_2_ph])) certPhLagNum1Y5Cut3D)
  linarith

private theorem ph_1BQCut_sp_ge {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 301 / 100 ≤ y4) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100)
    (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    (267 / 2000 : ℝ) ≤ lagrangeF56 y1 y2 y3 y4 y5 y6 := by
  have hcd : (qrToQ (mkQ 33 200) : ℝ) = 33 / 200 := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hr1 : (qrToQ (mkQ (-11) 100) : ℝ) = -(11 / 100 : ℝ) := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hc0 : (qrToQ (mkQ (-267) 2000) : ℝ) = -(267 / 2000 : ℝ) := by norm_num [mkQ, qrToQ,
    Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hD0 := ph_1B_cut_D0 h1 h2 h3 h5 h6
  have hF0 : (267 / 2000 : ℝ) ≤ lagrangeF56 y1 y2 y3 (301 / 100) y5 y6 := by
    by_cases hy1_lo : y1 ≤ 243 / 100
    · have hbase : (267 / 2000 : ℝ) ≤ lagrangeF56 y1 y2 y3 (301 / 100) 2 y6 := by
        by_cases hy1_226 : y1 ≤ 113 / 50
        · obtain ⟨hx, hpos, hu1, hu2, hu3, hea⟩ := ph_1B_box_ok (box := boxPh1BQCutSPLo) (d4_qr :=
          ⟨301, 99⟩) (d4val := 301 / 100)
            (by simp [boxPh1BQCutSPLo, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
              vec6_5_ph])
            qr_val_2_ph qr_val_226_ph ⟨le_rfl, by norm_num⟩ qr_val_301_ph ⟨by norm_num, le_rfl⟩
            qr_val_2_ph qr_val_2_ph qr_val_252_ph qr_val_301_ph ⟨le_rfl, by norm_num⟩ ⟨by norm_num,
              le_rfl⟩
            ⟨h1.1, hy1_226⟩ h2 h3 ⟨le_rfl, le_rfl⟩ h6
          have hres := lagrange4_1BQCutSP_pos_j4 (mkQ 33 200) (mkQ (-11) 100) (mkQ (-267) 2000)
            cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQCut
            ph_siMem_halfSubLag ph_siMem_twoDihLag (V2Sound.siMem_packQR56 _) (ph_siMem_c0EffLagPh
              _)
            boxPh1BQCutSPLo rfl rfl [] treePh1BQCutSPLo hpos hu1 hu2 hu3 hea certPh1BQCutSPLo
            ![y1, y2, y3, 301 / 100, 2, y6] hx (by simp)
          simp only [hcd, hr1, hc0, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val] at hres
          unfold lagrangeF56; linarith
        · push Not at hy1_226
          exact ph_1BQCut_sp_base3d ⟨hy1_226.le, h1.2⟩ h2 h3 h6
      have hmono := lagrangeF56_mono_y5 (by linarith) (by linarith) (by linarith) (by norm_num) h5.1
        (fun t ht => ph_1B_cut_D0 h1 h2 h3 ⟨ht.1, le_trans ht.2 h5.2⟩ h6)
        (fun t ht => upsX_pos_of_pent_face h3 h1 ⟨ht.1, by linarith [ht.2, h5.2]⟩)
        (fun t ht => ph_lagNum1_y5_eval (box := boxPhLagNum1Y5SPLo) (tree := treePhLagNum1Y5SPLo)
          (mem_tBox_of_6_ph
            (by simpa [boxPhLagNum1Y5SPLo, vec6_0_ph, qr_val_2_ph, qr_val_243_ph] using ⟨h1.1,
              hy1_lo⟩)
            (by simpa [boxPhLagNum1Y5SPLo, vec6_1_ph, qr_val_2_ph, qr_val_252_ph] using h2)
            (by simpa [boxPhLagNum1Y5SPLo, vec6_2_ph, qr_val_2_ph, qr_val_252_ph] using h3)
            (by simp [boxPhLagNum1Y5SPLo, vec6_3_ph, qr_val_301_ph])
            (by simpa [boxPhLagNum1Y5SPLo, vec6_4_ph, qr_val_2_ph, qr_val_252_ph] using ⟨ht.1,
              le_trans ht.2 h5.2⟩)
            (by simpa [boxPhLagNum1Y5SPLo, vec6_5_ph, qr_val_252_ph, qr_val_301_ph] using h6))
              certPhLagNum1Y5SPLo)
      linarith
    · push Not at hy1_lo
      by_cases hy6_hi : 66 / 25 ≤ y6
      · have hbase := ph_1BQCut_sp_base3d ⟨by linarith, h1.2⟩ h2 h3 h6
        have hmono := lagrangeF56_mono_y5 (by linarith) (by linarith) (by linarith) (by norm_num)
          h5.1
          (fun t ht => ph_1B_cut_D0 h1 h2 h3 ⟨ht.1, le_trans ht.2 h5.2⟩ h6)
          (fun t ht => upsX_pos_of_pent_face h3 h1 ⟨ht.1, by linarith [ht.2, h5.2]⟩)
          (fun t ht => ph_lagNum1_y5_eval (box := boxPhLagNum1Y5SPHi) (tree := treePhLagNum1Y5SPHi)
            (mem_tBox_of_6_ph
              (by simpa [boxPhLagNum1Y5SPHi, vec6_0_ph, qr_val_243_ph, qr_val_252_ph] using
                ⟨hy1_lo.le, h1.2⟩)
              (by simpa [boxPhLagNum1Y5SPHi, vec6_1_ph, qr_val_2_ph, qr_val_252_ph] using h2)
              (by simpa [boxPhLagNum1Y5SPHi, vec6_2_ph, qr_val_2_ph, qr_val_252_ph] using h3)
              (by simp [boxPhLagNum1Y5SPHi, vec6_3_ph, qr_val_301_ph])
              (by simpa [boxPhLagNum1Y5SPHi, vec6_4_ph, qr_val_2_ph, qr_val_252_ph] using ⟨ht.1,
                le_trans ht.2 h5.2⟩)
              (by simpa [boxPhLagNum1Y5SPHi, vec6_5_ph, qr_val_264_ph, qr_val_301_ph] using ⟨hy6_hi,
                h6.2⟩)) certPhLagNum1Y5SPHi)
        linarith
      · push Not at hy6_hi
        obtain ⟨hx, hpos, hu1, hu2, hu3, hea⟩ := ph_1B_box_ok (box := boxPh1BQCutSPHiLo) (d4_qr :=
          ⟨301, 99⟩) (d4val := 301 / 100)
          (by simp [boxPh1BQCutSPHiLo, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph,
            vec6_5_ph])
          qr_val_243_ph qr_val_252_ph ⟨by norm_num, le_rfl⟩ qr_val_301_ph ⟨by norm_num, le_rfl⟩
          qr_val_2_ph qr_val_252_ph qr_val_252_ph qr_val_264_ph ⟨le_rfl, by norm_num⟩ ⟨by norm_num,
            by norm_num⟩
          ⟨hy1_lo.le, h1.2⟩ h2 h3 h5 ⟨h6.1, hy6_hi.le⟩
        have hres := lagrange5_pos_j5 (mkQ 33 200) (mkQ (-11) 100) (mkQ (-267) 2000)
          cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQCut
          ph_siMem_halfSubLag ph_siMem_twoDihLag (V2Sound.siMem_packQR56 _) (ph_siMem_c0EffLagPh _)
          boxPh1BQCutSPHiLo rfl [] treePh1BQCutSPHiLo hpos hu1 hu2 hu3 hea certPh1BQCutSPHiLo
          ![y1, y2, y3, 301 / 100, y5, y6] hx (by simp)
        simp only [hcd, hr1, hc0, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val] at hres
        unfold lagrangeF56; linarith
  exact lagrangeF56_ge_of_y4_lo h1 h2 h3 (by norm_num) h4 ⟨h5.1, by linarith⟩ ⟨by linarith, h6.2⟩
    hD0 hD
    (ph_lagNum1_pos h1 h2 h3 ⟨by norm_num, le_rfl⟩ ⟨h5.1, by linarith⟩ ⟨by linarith, h6.2⟩) hF0 (by
      norm_num)

private theorem ph_1BQCut_pp_ge {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 301 / 100 ≤ y4) (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100)
    (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    (267 / 2000 : ℝ) ≤ lagrangeF56 y1 y2 y3 y4 y5 y6 := by
  have hmain : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (301 / 100 ≤ a4) → (63 / 25 ≤ a5 ∧ a5 ≤ 301 / 100) → (63 / 25 ≤ a6 ∧ a6 ≤ 301 / 100) →
      0 ≤ deltaY a1 a2 a3 a4 a5 a6 → a2 ≤ a3 →
      (267 / 2000 : ℝ) ≤ lagrangeF56 a1 a2 a3 a4 a5 a6 := by
    intro a1 a2 a3 a4 a5 a6 ha1 ha2 ha3 ha4 ha5 ha6 haD h23
    obtain ⟨hx, hpos, hu1, hu2, hu3, hea⟩ := ph_1B_box_ok (box := boxPh1BQCutPPPin) (d4_qr := ⟨301,
      99⟩) (d4val := 301 / 100)
      (by simp [boxPh1BQCutPPPin, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph])
      qr_val_2_ph qr_val_252_ph ⟨le_rfl, le_rfl⟩ qr_val_301_ph ⟨by norm_num, le_rfl⟩
      qr_val_252_ph qr_val_252_ph qr_val_252_ph qr_val_252_ph ⟨by norm_num, by norm_num⟩ ⟨by
        norm_num, by norm_num⟩
      ha1 ha2 ha3 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    have hres := evPh3Lagrange_pos_j3 (siPackQR56 (mkQ 301 100)) (siPackQR56 (mkQ 63 25))
      (siPackQR56 (mkQ 63 25))
      (mkQ 33 200) (mkQ (-11) 100) (mkQ (-267) 2000)
      cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQCut
      ph_siMem_halfSubLag ph_siMem_twoDihLag (V2Sound.siMem_packQR56 _) (ph_siMem_c0EffLagPh _)
      boxPh1BQCutPPPin ⟨rfl, rfl, rfl⟩ rfl rfl rfl [(1, 2)] treePh1BQCutPPPin hpos hu1 hu2 hu3 hea
        certPh1BQCutPPPin
      ![a1, a2, a3, 301 / 100, 63 / 25, 63 / 25] hx (fun p hp => by
        simp only [List.mem_singleton] at hp
        subst hp
        exact h23)
    have hcd : (qrToQ (mkQ 33 200) : ℝ) = 33 / 200 := by norm_num [mkQ, qrToQ,
      Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    have hr1 : (qrToQ (mkQ (-11) 100) : ℝ) = -(11 / 100 : ℝ) := by norm_num [mkQ, qrToQ,
      Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    have hc0 : (qrToQ (mkQ (-267) 2000) : ℝ) = -(267 / 2000 : ℝ) := by norm_num [mkQ, qrToQ,
      Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    simp only [hcd, hr1, hc0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
    have hpin : (267 / 2000 : ℝ) ≤ lagrangeF56 a1 a2 a3 (301 / 100) (63 / 25) (63 / 25) := by
      unfold lagrangeF56
      linarith
    have hpp_num : ∀ u1 u2 u3 u5 u6 : ℝ, (2 ≤ u1 ∧ u1 ≤ 63 / 25) → (2 ≤ u2 ∧ u2 ≤ 63 / 25) → (2 ≤ u3
      ∧ u3 ≤ 63 / 25) →
        (63 / 25 ≤ u5 ∧ u5 ≤ 301 / 100) → (63 / 25 ≤ u6 ∧ u6 ≤ 301 / 100) →
        0 < num1 ((1 / 2 : ℝ) * rho u2 - 33 / 200) ((1 / 2 : ℝ) * rho u3 - 33 / 200)
          ((1 / 2 : ℝ) * rho u1 + 33 / 200) (xrr u1 u3 u5) (xrr u1 u2 u6) (xrr u2 u3 (301 / 100)) :=
      fun u1 u2 u3 u5 u6 hu1' hu2' hu3' hu5' hu6' =>
        ph_lagNum1_y5_eval (box := boxPhLagNum1Y5PP) (tree := treePhLagNum1Y5PP)
          (mem_tBox_of_6_ph
            (by simpa [boxPhLagNum1Y5PP, vec6_0_ph, qr_val_2_ph, qr_val_252_ph] using hu1')
            (by simpa [boxPhLagNum1Y5PP, vec6_1_ph, qr_val_2_ph, qr_val_252_ph] using hu2')
            (by simpa [boxPhLagNum1Y5PP, vec6_2_ph, qr_val_2_ph, qr_val_252_ph] using hu3')
            (by simp [boxPhLagNum1Y5PP, vec6_3_ph, qr_val_301_ph])
            (by simpa [boxPhLagNum1Y5PP, vec6_4_ph, qr_val_252_ph, qr_val_301_ph] using hu5')
            (by simpa [boxPhLagNum1Y5PP, vec6_5_ph, qr_val_252_ph, qr_val_301_ph] using hu6'))
              certPhLagNum1Y5PP
    have hstep1 := lagrangeF56_mono_y5 (by linarith) (by linarith) (by linarith) (by norm_num) ha5.1
      (fun t ht => deltaY_pos_1AMidPro_full_ph ha1 ha2 ha3 ⟨by norm_num, le_rfl⟩ ⟨ht.1, le_trans
        ht.2 ha5.2⟩ ⟨le_rfl, by norm_num⟩)
      (fun t ht => upsX_pos_of_pent_face ha3 ha1 ⟨by linarith [ht.1], by linarith [ht.2, ha5.2]⟩)
      (fun t ht => hpp_num a1 a2 a3 t (63 / 25) ha1 ha2 ha3 ⟨ht.1, le_trans ht.2 ha5.2⟩ ⟨le_rfl, by
        norm_num⟩)
    have hstep2 : lagrangeF56 a1 a2 a3 (301 / 100) a5 (63 / 25) ≤ lagrangeF56 a1 a2 a3 (301 / 100)
      a5 a6 := by
      rw [← lagrangeF56_swap23 a1 a2 a3 (301 / 100) a5 (63 / 25), ← lagrangeF56_swap23 a1 a2 a3 (301
        / 100) a5 a6]
      exact lagrangeF56_mono_y5 (by linarith) (by linarith) (by linarith) (by norm_num) ha6.1
        (fun t ht => deltaY_pos_1AMidPro_full_ph ha1 ha3 ha2 ⟨by norm_num, le_rfl⟩ ⟨ht.1, le_trans
          ht.2 ha6.2⟩ ha5)
        (fun t ht => upsX_pos_of_pent_face ha2 ha1 ⟨by linarith [ht.1], by linarith [ht.2, ha6.2]⟩)
        (fun t ht => hpp_num a1 a3 a2 t a5 ha1 ha3 ha2 ⟨ht.1, le_trans ht.2 ha6.2⟩ ha5)
    have hF0 : (267 / 2000 : ℝ) ≤ lagrangeF56 a1 a2 a3 (301 / 100) a5 a6 := by linarith
    have hD0 : 0 < deltaY a1 a2 a3 (301 / 100) a5 a6 :=
      deltaY_pos_1AMidPro_full_ph ha1 ha2 ha3 ⟨by norm_num, le_rfl⟩ ha5 ha6
    exact lagrangeF56_ge_of_y4_lo ha1 ha2 ha3 (by norm_num) ha4 ⟨by linarith, ha5.2⟩ ⟨by linarith,
      ha6.2⟩ hD0 haD
      (ph_lagNum1_pos ha1 ha2 ha3 ⟨by norm_num, le_rfl⟩ ⟨by linarith, ha5.2⟩ ⟨by linarith, ha6.2⟩)
        hF0 (by norm_num)
  rcases le_total y2 y3 with h23 | h32
  · exact hmain y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 hD h23
  · rw [lagrangeF56_swap23]
    have hD' : 0 ≤ deltaY y1 y3 y2 y4 y6 y5 := by
      have : deltaY y1 y3 y2 y4 y6 y5 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
      linarith
    exact hmain y1 y3 y2 y4 y6 y5 h1 h3 h2 h4 h6 h5 hD' h32

theorem ph_1BQCut_ge {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 301 / 100 ≤ y4) (h5 : 2 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100)
    (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    (267 / 2000 : ℝ) ≤ lagrangeF56 y1 y2 y3 y4 y5 y6 := by
  rcases le_or_gt y5 (63 / 25) with hy5_lo | hy5_hi
  · exact ph_1BQCut_sp_ge h1 h2 h3 h4 ⟨h5.1, hy5_lo⟩ h6 hD
  · exact ph_1BQCut_pp_ge h1 h2 h3 h4 ⟨hy5_hi.le, h5.2⟩ h6 hD

theorem ph_1BQCut_sym_ge {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 301 / 100 ≤ y4) (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 2 ≤ y6 ∧ y6 ≤ 301 / 100)
    (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    (267 / 2000 : ℝ) ≤ lagrangeF56 y1 y2 y3 y4 y5 y6 := by
  rw [← lagrangeF56_swap23]
  have hD' : 0 ≤ deltaY y1 y3 y2 y4 y6 y5 := by
    have : deltaY y1 y3 y2 y4 y6 y5 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
    linarith
  exact ph_1BQCut_ge h1 h3 h2 h4 h6 h5 hD'

end Kepler.Text.Local.PentHexDirect
