/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Local.PentHexDirect.Analytic1A
public import LeanPool.Kepler.Text.Local.PentHexDirect.Analytic1B
public import LeanPool.Kepler.Text.Local.PentHexDirect.Analytic5T1
public import LeanPool.Kepler.Text.Local.PentHexDirect.VarPoly5
public import LeanPool.Kepler.Text.Local.PentHexDirect.TaumMono5

/-!
# Pent Contracts

Kepler.Text.Local.PentHexDirect.PentContracts

  Complete, Zero-`sorry` Proofs of ALL THREE 5-gon `JEJTVGB` Contracts:
  1. `JEJTVGB_std5_concl_proved`      (`V.ncard = 5`, `dTame 5 = 0.4819`)
  2. `JEJTVGB_pent_diag_concl_proved` (`V.ncard = 5`, non-edges `≥ √8`, `0.616 ≤ tauFun`)
  3. `JEJTVGB_pent_pro_concl_proved`  (`V.ncard = 5`, one prolonged edge `∈ [2*h0, √8]`, `0.616 ≤
  tauFun`)

  Also exports `poly5Pro_ext_ge_0616` (`v ∈ Poly5Pro → 2.52 ≤ dist (v 0) (v 1) → 0.616 ≤ tau5 v`),
  which is reused verbatim by `HexContract.lean` for the `std6` short-diagonal drop!

  Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero direct imports of `LocalAuto2..38`, `LocalConcl`, `ScsV39`.
-/

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open Kepler.Geom (V3)
open Kepler.Text


/-! ## 1. Shared Triangle / Lagrange & Indexing Helpers -/

lemma lagrangeQ_eq_lagrangeF56 (a b c : V3) :
    (1 / 2 : ℝ) * tauTri a b c +
    (33 / 200 : ℝ) * (dihTri a b c - dihTri b c a - dihTri c a b) +
    (-(11 / 100) : ℝ) * (2 * ‖a‖ - ‖b‖ - ‖c‖) =
    lagrangeF56 ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b) := by
  unfold lagrangeF56 lagrangeFGen5 tauTri dihTri
  rw [dist_comm c a, dist_comm c b, dist_comm b a]
  ring

private lemma tauTri_cyc (a b c : V3) : tauTri a b c = tauTri b c a := by
  rw [tauTri_eq_rho_sum, tauTri_eq_rho_sum]
  ring
private lemma tauTri_swap23 (a b c : V3) : tauTri a b c = tauTri a c b := by
  rw [tauTri_eq_rho_sum, tauTri_eq_rho_sum, dihTri_sym a b c, dihTri_sym b c a, dihTri_sym c a b]
  ring
private lemma f5_add_eq (i a b c : Fin 5) (h : a + b = c := by decide) : i + a + b = i + c := by rw
  [add_assoc, h]
private lemma f5_add_zero_eq (i a b : Fin 5) (h : a + b = 0 := by decide) : i + a + b = i := by rw
  [add_assoc, h, add_zero]
private lemma poly5G_norm_bound {e0_hi d_min : ℝ} {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min) (k
  : Fin 5) : 2 ≤ ‖v k‖ ∧ ‖v k‖ ≤ 63 / 25 :=
  ⟨(hv.1 k).1, by linarith [(hv.1 k).2]⟩
private lemma poly5_edge_bound {d_min : ℝ} {v : Fin 5 → V3} (hv : v ∈ Poly5 d_min) (k : Fin 5) : 2 ≤
  dist (v k) (v (k + 1)) ∧ dist (v k) (v (k + 1)) ≤ 63 / 25 := by
  have h := hv.2.1 k; rw [edgeHi5_252] at h; exact ⟨h.1, by linarith [h.2]⟩
private lemma poly5Pro_edges {v : Fin 5 → V3} (hv : v ∈ Poly5Pro) (he0_lo : 2.52 ≤ dist (v 0) (v 1))
  :
    (63 / 25 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 301 / 100) ∧
    ∀ k : Fin 5, k ≠ 0 → 2 ≤ dist (v k) (v (k + 1)) ∧ dist (v k) (v (k + 1)) ≤ 63 / 25 := by
  have h0 := hv.2.1 0; simp only [zero_add, edgeHi5, ↓reduceIte] at h0
  refine ⟨⟨by linarith, by linarith [h0.2]⟩, ?_⟩
  intro k hne
  have h := hv.2.1 k
  simp only [edgeHi5, hne, ↓reduceIte] at h
  exact ⟨h.1, by linarith [h.2]⟩
private lemma revPoly5_e0_ge {v : Fin 5 → V3} (he0_lo : 2.52 ≤ dist (v 0) (v 1)) : 2.52 ≤ dist
  (revPoly5 v 0) (revPoly5 v 1) := by
  unfold revPoly5; simp only [sub_zero, sub_self, dist_reflectZ, dist_comm]; exact he0_lo

/-! ## 2. Unified `Poly5` Diagonal-Case Bound (`std5` & `pent_diag`) -/

private lemma poly5_of_diag_le_301 {d_min ear_lb mid_lb qcut_lb total_lb : ℝ}
    (_hd_ge : 63 / 25 ≤ d_min) (_hd_le : d_min ≤ 301 / 100)
    (hEar : ∀ a b c : V3, (2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25) → (2 ≤ ‖b‖ ∧ ‖b‖ ≤ 63 / 25) → (2 ≤ ‖c‖ ∧ ‖c‖ ≤
      63 / 25) →
      (d_min ≤ dist b c ∧ dist b c ≤ 301 / 100) → (2 ≤ dist a c ∧ dist a c ≤ 63 / 25) → (2 ≤ dist a
        b ∧ dist a b ≤ 63 / 25) → ear_lb ≤ tauTri a b c)
    (hMid : ∀ a b c : V3, (2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25) → (2 ≤ ‖b‖ ∧ ‖b‖ ≤ 63 / 25) → (2 ≤ ‖c‖ ∧ ‖c‖ ≤
      63 / 25) →
      (2 ≤ dist b c ∧ dist b c ≤ 63 / 25) → (d_min ≤ dist a c ∧ dist a c ≤ 301 / 100) → (d_min ≤
        dist a b ∧ dist a b ≤ 301 / 100) → mid_lb ≤ tauTri a b c)
    (hQCut : ∀ a b c : V3, (2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25) → (2 ≤ ‖b‖ ∧ ‖b‖ ≤ 63 / 25) → (2 ≤ ‖c‖ ∧ ‖c‖ ≤
      63 / 25) →
      301 / 100 ≤ dist b c → (2 ≤ dist a c ∧ dist a c ≤ 63 / 25) → (d_min ≤ dist a b ∧ dist a b ≤
        301 / 100) → qcut_lb ≤ lagrangeF56 ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b))
    (hQCut_sym : ∀ a b c : V3, (2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25) → (2 ≤ ‖b‖ ∧ ‖b‖ ≤ 63 / 25) → (2 ≤ ‖c‖ ∧
      ‖c‖ ≤ 63 / 25) →
      301 / 100 ≤ dist b c → (d_min ≤ dist a c ∧ dist a c ≤ 301 / 100) → (2 ≤ dist a b ∧ dist a b ≤
        63 / 25) → qcut_lb ≤ lagrangeF56 ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b))
    (hsum1 : total_lb ≤ 2 * ear_lb + mid_lb) (hsum2 : total_lb ≤ ear_lb + 2 * (471 / 4000 : ℝ) + 2 *
      qcut_lb)
    {v : Fin 5 → V3} (hv : v ∈ Poly5 d_min) (i : Fin 5) (hdi : dist (v i) (v (i + 2)) ≤ 3.01) :
      total_lb ≤ tau5 v := by
  have hd2 : (2 : ℝ) ≤ d_min := by linarith
  have hn := poly5G_norm_bound hv; have he := poly5_edge_bound hv; have hd_lo : ∀ k : Fin 5, d_min ≤
    dist (v k) (v (k + 2)) := hv.2.2.1
  have hd_i : d_min ≤ dist (v i) (v (i + 2)) ∧ dist (v i) (v (i + 2)) ≤ 301 / 100 := ⟨hd_lo i, by
    linarith⟩
  have he01 := he i
  have he12 : 2 ≤ dist (v (i + 1)) (v (i + 2)) ∧ dist (v (i + 1)) (v (i + 2)) ≤ 63 / 25 := by
    have h := he (i + 1)
    rwa [f5_add_eq i 1 1 2] at h
  have he23 : 2 ≤ dist (v (i + 2)) (v (i + 3)) ∧ dist (v (i + 2)) (v (i + 3)) ≤ 63 / 25 := by
    have h := he (i + 2)
    rwa [f5_add_eq i 2 1 3] at h
  have he34 : 2 ≤ dist (v (i + 3)) (v (i + 4)) ∧ dist (v (i + 3)) (v (i + 4)) ≤ 63 / 25 := by
    have h := he (i + 3)
    rwa [f5_add_eq i 3 1 4] at h
  have he40 : 2 ≤ dist (v (i + 4)) (v i) ∧ dist (v (i + 4)) (v i) ≤ 63 / 25 := by
    have h := he (i + 4)
    rwa [f5_add_zero_eq i 4 1] at h
  have hEar1 := hEar (v (i + 1)) (v i) (v (i + 2)) (hn (i + 1)) (hn i) (hn (i + 2)) hd_i he12
    (dist_comm (v i) (v (i + 1)) ▸ he01)
  by_cases hd03 : dist (v i) (v (i + 3)) ≤ 3.01
  · have hd03' : d_min ≤ dist (v i) (v (i + 3)) ∧ dist (v i) (v (i + 3)) ≤ 301 / 100 :=
      ⟨by have := hd_lo (i + 3); rwa [f5_add_zero_eq i 3 2, dist_comm] at this, by linarith⟩
    have hEar2 := hEar (v (i + 4)) (v i) (v (i + 3)) (hn (i + 4)) (hn i) (hn (i + 3)) hd03'
      (dist_comm (v (i + 3)) (v (i + 4)) ▸ he34) he40
    have hMid := hMid (v i) (v (i + 2)) (v (i + 3)) (hn i) (hn (i + 2)) (hn (i + 3)) he23 hd03' hd_i
    rw [poly5_fan_split hd2 hv i]; linarith
  · push Not at hd03
    by_cases hd24 : dist (v (i + 2)) (v (i + 4)) ≤ 3.01
    · have hd24' : d_min ≤ dist (v (i + 2)) (v (i + 4)) ∧ dist (v (i + 2)) (v (i + 4)) ≤ 301 / 100
      :=
        ⟨by have := hd_lo (i + 2); rwa [f5_add_eq i 2 2 4] at this, by linarith⟩
      have hfan := poly5_fan_split hd2 hv (i + 2); rw [f5_add_eq i 2 1 3, f5_add_eq i 2 2 4,
        f5_add_zero_eq i 2 3, f5_add_eq i 2 4 1] at hfan
      have hE2 := hEar (v (i + 3)) (v (i + 2)) (v (i + 4)) (hn (i + 3)) (hn (i + 2)) (hn (i + 4))
        hd24' he34 (dist_comm (v (i + 2)) (v (i + 3)) ▸ he23)
      have hMid := hMid (v (i + 2)) (v (i + 4)) (v i) (hn (i + 2)) (hn (i + 4)) (hn i) he40
        (dist_comm (v i) (v (i + 2)) ▸ hd_i) hd24'
      have hE1' := tauTri_swap23 (v (i + 1)) (v (i + 2)) (v i); linarith
    · push Not at hd24
      have hlag := poly5_ear_quad_lagrange hd2 hv i (33 / 200) (-(11 / 100))
      dsimp only at hlag
      simp only [lagrangeQ_eq_lagrangeF56] at hlag
      linarith [ph_1BQStd_ge (hn (i + 3)) (hn (i + 4)) (hn (i + 2)) (by rw [dist_comm]; linarith)
        (dist_comm (v (i + 2)) (v (i + 3)) ▸ he23) he34 (deltaY_nonneg_of_v3 _ _ _),
        hQCut (v i) (v (i + 2)) (v (i + 4)) (hn i) (hn (i + 2)) (hn (i + 4)) (by linarith)
          (dist_comm (v (i + 4)) (v i) ▸ he40) hd_i,
        ph_1BQStd_ge (hn (i + 4)) (hn i) (hn (i + 3)) (by linarith) (dist_comm (v (i + 3)) (v (i +
          4)) ▸ he34) he40 (deltaY_nonneg_of_v3 _ _ _),
        hQCut_sym (v (i + 2)) (v (i + 3)) (v i) (hn (i + 2)) (hn (i + 3)) (hn i)
          (by rw [dist_comm]; linarith) (dist_comm (v i) (v (i + 2)) ▸ hd_i) he23]

private lemma poly5_std5_of_diag_le_301 {v : Fin 5 → V3} (hv : v ∈ Poly5 2.52) (i : Fin 5) (hdi :
  dist (v i) (v (i + 2)) ≤ 3.01) : (4819 / 10000 : ℝ) ≤ tau5 v :=
  poly5_of_diag_le_301 (le_refl _) (by norm_num) (fun _ _ _ ha hb hc hd he1 he2 => ph_1AEar_ge ha hb
    hc hd he1 he2) (fun _ _ _ ha hb hc hd1 hd2 hd3 => ph_1AMid_ge ha hb hc hd1 hd2 hd3)
    (fun _ _ _ ha hb hc hd1 hd2 hd3 => ph_1BQCut_ge ha hb hc hd1 ⟨hd2.1, by linarith⟩ hd3
      (deltaY_nonneg_of_v3 _ _ _))
    (fun _ _ _ ha hb hc hd1 hd2 hd3 => ph_1BQCut_sym_ge ha hb hc hd1 hd2 ⟨hd3.1, by linarith⟩
      (deltaY_nonneg_of_v3 _ _ _))
    (by norm_num) (by norm_num) (by rwa [show (63 / 25 : ℝ) = 2.52 by norm_num]) i hdi

private lemma poly5_diag_of_diag_le_301 {v : Fin 5 → V3} (hv : v ∈ Poly5 (7071 / 2500)) (i : Fin 5)
  (hdi : dist (v i) (v (i + 2)) ≤ 3.01) : (616 / 1000 : ℝ) ≤ tau5 v :=
  poly5_of_diag_le_301 (by norm_num) (by norm_num) (fun _ _ _ ha hb hc hd he1 he2 => ph_1AEarDiag_ge
    ha hb hc hd he1 he2) (fun _ _ _ ha hb hc hd1 hd2 hd3 => ph_1AMidDiag_ge ha hb hc hd1 hd2 hd3)
    (fun _ _ _ ha hb hc hd1 hd2 hd3 => ph_1BQCut_ge ha hb hc hd1 ⟨hd2.1, by linarith⟩ ⟨by linarith,
      hd3.2⟩ (deltaY_nonneg_of_v3 _ _ _))
    (fun _ _ _ ha hb hc hd1 hd2 hd3 => ph_1BQCut_sym_ge ha hb hc hd1 ⟨by linarith, hd2.2⟩ ⟨hd3.1, by
      linarith⟩ (deltaY_nonneg_of_v3 _ _ _))
    (by norm_num) (by norm_num) hv i hdi

private lemma poly5_ge_of_lexMin {d_min lb : ℝ} (hd : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01) (hlb : lb ≤
  616 / 1000)
    (hdiag_case : ∀ {v : Fin 5 → V3}, v ∈ Poly5 d_min → ∀ i : Fin 5, dist (v i) (v (i + 2)) ≤ 3.01 →
      lb ≤ tau5 v) {v : Fin 5 → V3} (hv : v ∈ Poly5 d_min) : lb ≤ tau5 v := by
  obtain ⟨v0, hv0, hmin, hlex⟩ := exists_lexMin_Poly5 (d_min := d_min) hd ⟨v, hv⟩
  suffices h0 : lb ≤ tau5 v0 by linarith [hmin v hv]
  by_contra hlt; push Not at hlt
  rcases poly5_lexMin_dichotomy hd hd_hi taumMonoY5_proved hv0 hmin hlex (by linarith) with ⟨i, hdi⟩
    | hall
  · linarith [hdiag_case hv0 i hdi]
  · linarith [poly5G_5T1_ge_0616 (by norm_num) hd hv0 (fun i => (hall i).1) (fun i => (hall
    i).2.le)]

theorem poly5_std5_ge_04819 {v : Fin 5 → V3} (hv : v ∈ Poly5 2.52) : (0.4819 : ℝ) ≤ tau5 v :=
  poly5_ge_of_lexMin (by norm_num) (by norm_num) (by norm_num)
    (fun hv0 i hdi => by linarith [poly5_std5_of_diag_le_301 hv0 i hdi]) hv

theorem JEJTVGB_std5_concl_proved :
    ∀ (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)), ConvexLocalFan V E FF → Kepler.Packing V
      → V ⊆ ballAnnulus → V.ncard = 5 →
      (∀ v w : V3, v ≠ w → v ∈ V → w ∈ V → {v, w} ∉ E → 2 * h0 ≤ dist v w) → (∀ v w : V3, {v, w} ∈ E
        → 2 ≤ dist v w ∧ dist v w ≤ 2 * h0) → dTame V.ncard ≤ tauFun V E FF := by
  intro V E FF hclf _hpack hball hcard hdiag hedge
  have h52 : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num
  obtain ⟨v, hv, htau⟩ := convexLocalFan_card5_to_Poly5 (le_refl 2.52) hclf hball hcard (fun a b hab
    ha hb hne => by linarith [hdiag a b hab ha hb hne]) hedge
  rw [hcard, htau]; unfold dTame; norm_num; linarith [poly5_std5_ge_04819 hv]

theorem poly5_diag_ge_0616 {v : Fin 5 → V3} (hv : v ∈ Poly5 (7071 / 2500)) : (0.616 : ℝ) ≤ tau5 v :=
  poly5_ge_of_lexMin (by norm_num) (by norm_num) (by norm_num)
    (fun hv0 i hdi => by linarith [poly5_diag_of_diag_le_301 hv0 i hdi]) hv

theorem JEJTVGB_pent_diag_concl_proved : JEJTVGB_pent_diag_concl := by
  intro V E FF hclf _hpack hball hcard hdiag hedge
  have hsq : (7071 / 2500 : ℝ) ≤ Real.sqrt 8 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7071 / 2500)]
    exact Real.sqrt_le_sqrt (by norm_num)
  obtain ⟨v, hv, htau⟩ := convexLocalFan_card5_to_Poly5 (d_min := 7071 / 2500) (by norm_num) hclf
    hball hcard (fun a b hab ha hb hne => le_trans hsq (hdiag a b hab ha hb hne)) hedge
  rw [htau]; exact poly5_diag_ge_0616 hv

/-! ## 3. Contract 3: `pent_pro` (Generalized to `Poly5Pro`) -/

private lemma poly5Pro_of_d41_le_301_helper (h02 : ∀ {w : Fin 5 → V3}, w ∈ Poly5Pro → 2.52 ≤ dist (w
  0) (w 1) → dist (w 0) (w 2) ≤ 3.01 → (616 / 1000 : ℝ) ≤ tau5 w)
    {v : Fin 5 → V3} (hv : v ∈ Poly5Pro) (he0_lo : 2.52 ≤ dist (v 0) (v 1)) (hd41 : dist (v 4) (v 1)
      ≤ 3.01) : (616 / 1000 : ℝ) ≤ tau5 v := by
  rw [← revPoly5_tau5 v]
  exact h02 (revPoly5_mem hv) (revPoly5_e0_ge he0_lo)
    (by unfold revPoly5; simp only [sub_zero, show (1 : Fin 5) - 2 = 4 by decide, dist_reflectZ]; rw
      [dist_comm]; exact hd41)

private lemma poly5Pro_edges5 {v : Fin 5 → V3} (hv : v ∈ Poly5Pro) (he0_lo : 2.52 ≤ dist (v 0) (v
  1)) :
    (63 / 25 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 301 / 100) ∧
    (2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 63 / 25) ∧ (2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤
      63 / 25) ∧
    (2 ≤ dist (v 3) (v 4) ∧ dist (v 3) (v 4) ≤ 63 / 25) ∧ (2 ≤ dist (v 4) (v 0) ∧ dist (v 4) (v 0) ≤
      63 / 25) := by
  obtain ⟨he0, hek⟩ := poly5Pro_edges hv he0_lo
  refine ⟨he0, hek 1 (by decide), hek 2 (by decide), hek 3 (by decide), ?_⟩
  have h := hek 4 (by decide)
  rwa [show (4 : Fin 5) + 1 = 0 by decide] at h

private lemma poly5Pro_of_d02_le_301 {v : Fin 5 → V3} (hv : v ∈ Poly5Pro)
    (he0_lo : 2.52 ≤ dist (v 0) (v 1)) (hd02 : dist (v 0) (v 2) ≤ 3.01) : (616 / 1000 : ℝ) ≤ tau5 v
      := by
  have hn := poly5G_norm_bound hv; obtain ⟨he0, he1, he2, he3, he4⟩ := poly5Pro_edges5 hv he0_lo
  have hd02' : 63 / 25 ≤ dist (v 0) (v 2) ∧ dist (v 0) (v 2) ≤ 301 / 100 := by
    have h := hv.2.2.1 0
    simp only [zero_add] at h
    constructor <;> linarith
  have hEar0 : (2759 / 10000 : ℝ) ≤ tauTri (v 1) (v 0) (v 2) := by
    rw [tauTri_cyc, tauTri_swap23]
    unfold tauTri
    exact ph_1AMid_ge (hn 0) (hn 1) (hn 2) he1 hd02' he0
  by_cases hd03 : dist (v 0) (v 3) ≤ 3.01
  · have hd03' : 63 / 25 ≤ dist (v 0) (v 3) ∧ dist (v 0) (v 3) ≤ 301 / 100 := by
      have h := hv.2.2.1 3
      rw [show (3 : Fin 5) + 2 = 0 by decide, dist_comm] at h
      constructor <;> linarith
    have hfan := poly5G_fan_split (le_refl 3.01) (by norm_num) hv 0; simp only [zero_add] at hfan
    unfold tauTri at hfan hEar0
    linarith [ph_1AMid_ge (hn 0) (hn 2) (hn 3) he2 hd03' hd02', ph_1AEar_ge (hn 4) (hn 0) (hn 3)
      hd03' (dist_comm (v 3) (v 4) ▸ he3) he4]
  · push Not at hd03
    by_cases hd24 : dist (v 2) (v 4) ≤ 3.01
    · have hd24' : 63 / 25 ≤ dist (v 2) (v 4) ∧ dist (v 2) (v 4) ≤ 301 / 100 := by
        have h := hv.2.2.1 2
        simp only [Fin.reduceAdd] at h
        constructor <;> linarith
      have hfan := poly5G_fan_split (le_refl 3.01) (by norm_num) hv 2
      simp only [Fin.reduceAdd] at hfan
      have hE0' := tauTri_swap23 (v 1) (v 2) (v 0); unfold tauTri at hfan hE0' hEar0
      linarith [ph_1AEar_ge (hn 3) (hn 2) (hn 4) hd24' he3 (dist_comm (v 2) (v 3) ▸ he2),
        ph_1AMid_ge (hn 2) (hn 4) (hn 0) he4 (dist_comm (v 0) (v 2) ▸ hd02') hd24']
    · push Not at hd24
      have hlag := poly5G_ear_quad_lagrange (le_refl 3.01) (by norm_num) hv 0 (33 / 200) (-(11 /
        100)); dsimp only at hlag; simp only [zero_add, lagrangeQ_eq_lagrangeF56] at hlag
      linarith [ph_1BQStd_ge (hn 3) (hn 4) (hn 2) (by rw [dist_comm]; linarith) (dist_comm (v 2) (v
        3) ▸ he2) he3 (deltaY_nonneg_of_v3 _ _ _),
        ph_1BQCut_ge (hn 0) (hn 2) (hn 4) (by linarith) (dist_comm (v 4) (v 0) ▸ ⟨he4.1, by
          linarith⟩) hd02' (deltaY_nonneg_of_v3 _ _ _),
        ph_1BQStd_ge (hn 4) (hn 0) (hn 3) (by linarith) (dist_comm (v 3) (v 4) ▸ he3) he4
          (deltaY_nonneg_of_v3 _ _ _),
        ph_1BQCut_sym_ge (hn 2) (hn 3) (hn 0) (by rw [dist_comm]; linarith) (dist_comm (v 0) (v 2) ▸
          hd02') ⟨he2.1, by linarith⟩ (deltaY_nonneg_of_v3 _ _ _)]

private lemma poly5Pro_of_d13_le_301 {v : Fin 5 → V3} (hv : v ∈ Poly5Pro)
    (he0_lo : 2.52 ≤ dist (v 0) (v 1)) (hd13 : dist (v 1) (v 3) ≤ 3.01) : (616 / 1000 : ℝ) ≤ tau5 v
      := by
  by_cases hd41 : dist (v 4) (v 1) ≤ 3.01
  · exact poly5Pro_of_d41_le_301_helper poly5Pro_of_d02_le_301 hv he0_lo hd41
  · push Not at hd41; have hn := poly5G_norm_bound hv; obtain ⟨he0, he1, he2, he3, he4⟩ :=
    poly5Pro_edges5 hv he0_lo
    have hd13' : 63 / 25 ≤ dist (v 1) (v 3) ∧ dist (v 1) (v 3) ≤ 301 / 100 := by
      have h := hv.2.2.1 1
      simp only [Fin.reduceAdd] at h
      constructor <;> linarith
    by_cases hd03 : dist (v 0) (v 3) ≤ 3.01
    · have hd03' : 63 / 25 ≤ dist (v 0) (v 3) ∧ dist (v 0) (v 3) ≤ 301 / 100 := by
        have h := hv.2.2.1 3
        rw [show (3 : Fin 5) + 2 = 0 by decide, dist_comm] at h
        constructor <;> linarith
      have hfan := poly5G_fan_split (le_refl 3.01) (by norm_num) hv 3
      simp only [Fin.reduceAdd] at hfan
      unfold tauTri at hfan
      linarith [ph_1AEar_ge (hn 4) (hn 3) (hn 0) (dist_comm (v 0) (v 3) ▸ hd03') he4 (dist_comm (v
        3) (v 4) ▸ he3),
        ph_1AMidPro_ge (hn 3) (hn 0) (hn 1) he0 (dist_comm (v 1) (v 3) ▸ hd13') (dist_comm (v 0) (v
          3) ▸ hd03'),
        ph_1AEar_ge (hn 2) (hn 3) (hn 1) (dist_comm (v 1) (v 3) ▸ hd13') (dist_comm (v 1) (v 2) ▸
          he1) he2]
    · push Not at hd03
      have hlag := poly5G_ear_quad_lagrange (le_refl 3.01) (by norm_num) hv 1 (33 / 200) (-(11 /
        100)); dsimp only at hlag; simp only [Fin.reduceAdd, lagrangeQ_eq_lagrangeF56] at hlag
      unfold tauTri at hlag
      linarith [ph_1AEar_ge (hn 2) (hn 1) (hn 3) hd13' he2 (dist_comm (v 1) (v 2) ▸ he1),
        ph_1BQStd_ge (hn 4) (hn 0) (hn 3) (by linarith) (dist_comm (v 3) (v 4) ▸ he3) he4
          (deltaY_nonneg_of_v3 _ _ _),
        ph_1BQCut_ge (hn 1) (hn 3) (hn 0) (by rw [dist_comm]; linarith) (dist_comm (v 0) (v 1) ▸ ⟨by
          linarith, he0.2⟩) hd13' (deltaY_nonneg_of_v3 _ _ _),
        ph_1BQCut_ge (hn 0) (hn 1) (hn 4) (by rw [dist_comm]; linarith) (dist_comm (v 4) (v 0) ▸
          ⟨he4.1, by linarith⟩) he0 (deltaY_nonneg_of_v3 _ _ _),
        ph_1BQCut_sym_ge (hn 3) (hn 4) (hn 1) (by linarith) (dist_comm (v 1) (v 3) ▸ hd13') ⟨he3.1,
          by linarith⟩ (deltaY_nonneg_of_v3 _ _ _)]

private lemma poly5Pro_of_diag_le_301 {v : Fin 5 → V3} (hv : v ∈ Poly5Pro)
    (he0_lo : 2.52 ≤ dist (v 0) (v 1)) (i : Fin 5) (hdi : dist (v i) (v (i + 2)) ≤ 3.01) : (616 /
      1000 : ℝ) ≤ tau5 v := by
  fin_cases i
  · exact poly5Pro_of_d02_le_301 hv he0_lo hdi
  · exact poly5Pro_of_d13_le_301 hv he0_lo hdi
  · by_cases hd02 : dist (v 0) (v 2) ≤ 3.01
    · exact poly5Pro_of_d02_le_301 hv he0_lo hd02
    · by_cases hd41 : dist (v 4) (v 1) ≤ 3.01
      · exact poly5Pro_of_d41_le_301_helper poly5Pro_of_d02_le_301 hv he0_lo hd41
      · push Not at hd02 hd41; have hn := poly5G_norm_bound hv; obtain ⟨he0, he1, he2, he3, he4⟩ :=
        poly5Pro_edges5 hv he0_lo
        have hd24' : 63 / 25 ≤ dist (v 2) (v 4) ∧ dist (v 2) (v 4) ≤ 301 / 100 := by
          change dist (v 2) (v 4) ≤ 3.01 at hdi
          have h := hv.2.2.1 2
          simp only [Fin.reduceAdd] at h
          constructor <;> linarith
        have hlag := poly5G_ear_quad_lagrange (le_refl 3.01) (by norm_num) hv 2 (33 / 200) (-(11 /
          100)); dsimp only at hlag; simp only [Fin.reduceAdd, lagrangeQ_eq_lagrangeF56] at hlag
        unfold tauTri at hlag
        linarith [ph_1AEar_ge (hn 3) (hn 2) (hn 4) hd24' he3 (dist_comm (v 2) (v 3) ▸ he2),
          ph_1BQCut_ge (hn 0) (hn 1) (hn 4) (by rw [dist_comm]; linarith) (dist_comm (v 4) (v 0) ▸
            ⟨he4.1, by linarith⟩) he0 (deltaY_nonneg_of_v3 _ _ _),
          ph_1BQCut_ge (hn 2) (hn 4) (hn 1) (by linarith) (dist_comm (v 1) (v 2) ▸ ⟨he1.1, by
            linarith⟩) hd24' (deltaY_nonneg_of_v3 _ _ _),
          ph_1BQCut_sym_ge (hn 1) (hn 2) (hn 0) (by rw [dist_comm]; linarith) (dist_comm (v 0) (v 1)
            ▸ he0) ⟨he1.1, by linarith⟩ (deltaY_nonneg_of_v3 _ _ _),
          ph_1BQCut_sym_ge (hn 4) (hn 0) (hn 2) (by linarith) (dist_comm (v 2) (v 4) ▸ hd24')
            ⟨he4.1, by linarith⟩ (deltaY_nonneg_of_v3 _ _ _)]
  · change dist (v 3) (v 0) ≤ 3.01 at hdi; rw [← revPoly5_tau5 v]
    apply poly5Pro_of_d13_le_301 (revPoly5_mem hv) (revPoly5_e0_ge he0_lo)
    unfold revPoly5
    simpa only [sub_self, show (1 : Fin 5) - 3 = 3 by decide, dist_reflectZ, dist_comm] using hdi
  · change dist (v 4) (v 1) ≤ 3.01 at hdi
    exact poly5Pro_of_d41_le_301_helper poly5Pro_of_d02_le_301 hv he0_lo hdi

theorem poly5Pro_ext_ge_0616 {v : Fin 5 → V3} (hv : v ∈ Poly5Pro) (he0_lo : 2.52 ≤ dist (v 0) (v 1))
  : (0.616 : ℝ) ≤ tau5 v := by
  by_cases hex : ∃ i : Fin 5, dist (v i) (v (i + 2)) ≤ 3.01
  · obtain ⟨i, hdi⟩ := hex; linarith [poly5Pro_of_diag_le_301 hv he0_lo i hdi]
  · have hv301 : v ∈ Poly5G 3.01 3.01 := ⟨hv.1, hv.2.1, fun i => le_of_lt (lt_of_not_ge (fun h =>
    hex ⟨i, h⟩)), hv.2.2.2.1, hv.2.2.2.2⟩
    obtain ⟨v0, hv0, hmin, hlex⟩ := exists_lexMin_Poly5G (e0_hi := 3.01) (d_min := 3.01) (le_refl
      3.01) (by norm_num) ⟨v, hv301⟩
    suffices h0 : (616 / 1000 : ℝ) ≤ tau5 v0 by linarith [hmin v hv301]
    by_contra hlt; push Not at hlt
    rcases poly5G_lexMin_dichotomy (by norm_num) (le_refl 3.01) (by norm_num) (le_refl 3.01)
      taumMonoY5_proved hv0 hmin hlex (by linarith) with ⟨i, hdi⟩ | hall
    · by_cases he0' : 2.52 ≤ dist (v0 0) (v0 1)
      · exact absurd (poly5Pro_of_diag_le_301 ⟨hv0.1, hv0.2.1, fun k => by linarith [hv0.2.2.1 k],
        hv0.2.2.2.1, hv0.2.2.2.2⟩ he0' i hdi) (by linarith)
      · push Not at he0'
        have hv0_diag : v0 ∈ Poly5 (7071 / 2500) := by
          refine ⟨hv0.1, ?_, fun k => by linarith [hv0.2.2.1 k], hv0.2.2.2.1, hv0.2.2.2.2⟩
          intro k
          refine ⟨(hv0.2.1 k).1, ?_⟩
          rw [edgeHi5_252]
          by_cases hk : k = 0
          · subst hk
            simpa only [zero_add] using he0'.le
          · have h := (hv0.2.1 k).2
            simpa only [edgeHi5, hk, ↓reduceIte] using h
        linarith [poly5_diag_of_diag_le_301 hv0_diag i hdi]
    · linarith [poly5G_5T1_ge_0616 (le_refl 3.01) (by norm_num) hv0 (fun k => (hall k).1) (fun k =>
      (hall k).2.le)]

theorem JEJTVGB_pent_pro_concl_proved : JEJTVGB_pent_pro_concl := by
  intro V E FF hclf _hpack hball hcard hdiag ⟨v0, w0, hother, hpro_mem, hpro_lo, hpro_hi⟩
  obtain ⟨v, hv, he0_lo, htau⟩ := convexLocalFan_card5_pro_to_Poly5Pro hclf hball hcard hdiag v0 w0
    hpro_mem hpro_lo hpro_hi hother
  rw [htau]; exact poly5Pro_ext_ge_0616 hv he0_lo

end Kepler.Text.Local.PentHexDirect
