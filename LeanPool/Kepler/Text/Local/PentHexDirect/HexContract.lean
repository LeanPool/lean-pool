/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Local.PentHexDirect.PentContracts
public import LeanPool.Kepler.Text.Local.PentHexDirect.Analytic6T1
public import LeanPool.Kepler.Text.Local.PentHexDirect.VarPoly6
public import LeanPool.Kepler.Text.Local.PentHexDirect.HexGeom

/-!
# Hex Contract

Kepler.Text.Local.PentHexDirect.HexContract

  Complete, Zero-`sorry` Proof of Contract 4: **`JEJTVGB_std6_concl_proved`**
  (`V.ncard = 6`, `dTame 6 = 0.712`):
  - Short diagonal `≤ 3.01`: `poly6_short_diag_split` → `1AEar` (`0.1030`) + `Poly5Pro` (`0.616`) =
  `0.7190 > 0.712`.
  - Main diagonal `≤ 3.01` (all short diags `> 3.01`): `poly6_main_diag_split` → two 4-gons (`2 ×
  0.4670 = 0.9340 > 0.712`).
  - All edges `= 2`, all diags `> 3.01`: `poly6_6T1_ge_0712` (`≥ 0.712`).

  Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero direct imports of `LocalAuto2..38`, `LocalConcl`, `ScsV39`.
-/

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open Kepler.Geom (V3)
open Kepler.Text


private lemma poly6_norm_bound {v : Fin 6 → V3} (hv : v ∈ Poly6 2.52) (k : Fin 6) :
    2 ≤ ‖v k‖ ∧ ‖v k‖ ≤ 63 / 25 :=
  ⟨(hv.1 k).1, by linarith [(hv.1 k).2]⟩

private lemma poly6_edge_bound {v : Fin 6 → V3} (hv : v ∈ Poly6 2.52) (k : Fin 6) :
    2 ≤ dist (v k) (v (k + 1)) ∧ dist (v k) (v (k + 1)) ≤ 63 / 25 :=
  ⟨(hv.2.1 k).1, by linarith [(hv.2.1 k).2]⟩

private lemma poly6_short_diag_ge_0712 {v : Fin 6 → V3} (hv : v ∈ Poly6 2.52)
    (k : Fin 6) (hshort : dist (v k) (v (k + 2)) ≤ 3.01) :
    (712 / 1000 : ℝ) ≤ tau6 v := by
  let m : Fin 6 := k + 1
  have hm5 : m + 5 = k := f6_15 k
  have hm1 : m + 1 = k + 2 := f6_11 k
  have hsh : dist (v (m + 5)) (v (m + 1)) ≤ 3.01 := by rw [hm5, hm1]; exact hshort
  obtain ⟨hw_mem, hw01, htau⟩ := poly6_short_diag_split hv m hsh
  have h5 := poly5Pro_ext_ge_0616 hw_mem hw01
  have hn := poly6_norm_bound hv
  have he := poly6_edge_bound hv
  have hd_ear : 63 / 25 ≤ dist (v (m + 1)) (v (m + 5)) ∧ dist (v (m + 1)) (v (m + 5)) ≤ 301 / 100 :=
    by
    rw [hm5, hm1, dist_comm]; exact ⟨by linarith [hv.2.2.1 k], by linarith⟩
  have hEar : (103 / 1000 : ℝ) ≤ tauTri (v m) (v (m + 1)) (v (m + 5)) := by
    unfold tauTri
    exact ph_1AEar_ge (hn m) (hn (m + 1)) (hn (m + 5)) hd_ear
      (by rw [hm5, dist_comm]; exact he k) (he m)
  linarith

private lemma poly6_half_quad_ge_0467 {v : Fin 6 → V3} (hv : v ∈ Poly6 2.52)
    (j : Fin 6) (hmain : dist (v j) (v (j + 3)) ≤ 3.01)
    (hshort : ∀ k : Fin 6, 3.01 < dist (v k) (v (k + 2))) :
    (467 / 1000 : ℝ) ≤ quadTau (v j) (v (j + 1)) (v (j + 2)) (v (j + 3)) := by
  have hlag := (poly6_main_diag_split hv j hmain).2.2.2 (33 / 200) (-(11 / 100))
  dsimp only at hlag
  rw [lagrangeQ_eq_lagrangeF56, lagrangeQ_eq_lagrangeF56, lagrangeQ_eq_lagrangeF56,
    lagrangeQ_eq_lagrangeF56] at hlag
  have hn := poly6_norm_bound hv
  have he := poly6_edge_bound hv
  have he0 := he j
  have he1 : 2 ≤ dist (v (j + 1)) (v (j + 2)) ∧ dist (v (j + 1)) (v (j + 2)) ≤ 63 / 25 := by
    have := he (j + 1); rwa [f6_11] at this
  have he2 : 2 ≤ dist (v (j + 2)) (v (j + 3)) ∧ dist (v (j + 2)) (v (j + 3)) ≤ 63 / 25 := by
    have := he (j + 2); rwa [f6_21] at this
  have hd03 : 63 / 25 ≤ dist (v j) (v (j + 3)) ∧ dist (v j) (v (j + 3)) ≤ 301 / 100 :=
    ⟨by linarith [hv.2.2.2.1 j], by linarith⟩
  have hd02 : 301 / 100 < dist (v j) (v (j + 2)) := by linarith [hshort j]
  have hd13 : 301 / 100 < dist (v (j + 1)) (v (j + 3)) := by
    have := hshort (j + 1); rw [f6_12] at this; linarith
  have hQ1 : (471 / 4000 : ℝ) ≤ lagrangeF56 ‖v (j + 1)‖ ‖v (j + 2)‖ ‖v j‖
      (dist (v (j + 2)) (v j)) (dist (v (j + 1)) (v j)) (dist (v (j + 1)) (v (j + 2))) :=
    ph_1BQStd_ge (hn (j + 1)) (hn (j + 2)) (hn j) (by rw [dist_comm]; linarith)
      (by rw [dist_comm]; exact he0) he1 (deltaY_nonneg_of_v3 _ _ _)
  have hQ2 : (267 / 2000 : ℝ) ≤ lagrangeF56 ‖v (j + 3)‖ ‖v j‖ ‖v (j + 2)‖
      (dist (v j) (v (j + 2))) (dist (v (j + 3)) (v (j + 2))) (dist (v (j + 3)) (v j)) :=
    ph_1BQCut_ge (hn (j + 3)) (hn j) (hn (j + 2)) hd02.le
      (by rw [dist_comm]; exact ⟨he2.1, by linarith⟩) (by rw [dist_comm]; exact hd03)
        (deltaY_nonneg_of_v3 _ _ _)
  have hQ3 : (471 / 4000 : ℝ) ≤ lagrangeF56 ‖v (j + 2)‖ ‖v (j + 3)‖ ‖v (j + 1)‖
      (dist (v (j + 3)) (v (j + 1))) (dist (v (j + 2)) (v (j + 1))) (dist (v (j + 2)) (v (j + 3)))
        :=
    ph_1BQStd_ge (hn (j + 2)) (hn (j + 3)) (hn (j + 1)) (by rw [dist_comm]; linarith)
      (by rw [dist_comm]; exact he1) he2 (deltaY_nonneg_of_v3 _ _ _)
  have hQ4 : (267 / 2000 : ℝ) ≤ lagrangeF56 ‖v j‖ ‖v (j + 1)‖ ‖v (j + 3)‖
      (dist (v (j + 1)) (v (j + 3))) (dist (v j) (v (j + 3))) (dist (v j) (v (j + 1))) :=
    ph_1BQCut_sym_ge (hn j) (hn (j + 1)) (hn (j + 3)) hd13.le hd03 ⟨he0.1, by linarith⟩
      (deltaY_nonneg_of_v3 _ _ _)
  linarith

theorem poly6_std6_ge_0712 {v : Fin 6 → V3} (hv : v ∈ Poly6 2.52) :
    (0.712 : ℝ) ≤ tau6 v := by
  obtain ⟨v0, hv0, hmin, hlex⟩ := exists_lexMin_Poly6 (d_min := 2.52) (by norm_num) ⟨v, hv⟩
  suffices h0 : (712 / 1000 : ℝ) ≤ tau6 v0 by linarith [hmin v hv]
  by_contra hlt; push Not at hlt
  rcases poly6_lexMin_dichotomy (by norm_num) (by norm_num) taumMonoY5_proved hv0 hmin hlex (by
    linarith) with
    ⟨k, hshort⟩ | ⟨i, hmain⟩ | hall
  · linarith [poly6_short_diag_ge_0712 hv0 k hshort]
  · by_cases hex_sh : ∃ k : Fin 6, dist (v0 k) (v0 (k + 2)) ≤ 3.01
    · obtain ⟨k, hsh⟩ := hex_sh; linarith [poly6_short_diag_ge_0712 hv0 k hsh]
    · have hsh_all : ∀ k : Fin 6, 3.01 < dist (v0 k) (v0 (k + 2)) :=
        fun k => lt_of_not_ge (fun h => hex_sh ⟨k, h⟩)
      have hsplit := (poly6_main_diag_split hv0 i hmain).1
      have hq1 := poly6_half_quad_ge_0467 hv0 i hmain hsh_all
      have hmain2 : dist (v0 (i + 3)) (v0 ((i + 3) + 3)) ≤ 3.01 := by
        rw [f6_33, dist_comm]; exact hmain
      have hq2 := poly6_half_quad_ge_0467 hv0 (i + 3) hmain2 hsh_all
      rw [f6_31, f6_32, f6_33] at hq2
      linarith
  · linarith [poly6_6T1_ge_0712 (by norm_num) hv0 (fun i => (hall i).1) (fun i => (hall i).2.1.le)]

/-- **Contract 4 (`std6`)**: exact type match to `LocalAuto1.JEJTVGB_std_concl` at `V.ncard = 6`. -/
theorem JEJTVGB_std6_concl_proved :
    ∀ (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)),
      ConvexLocalFan V E FF → Kepler.Packing V → V ⊆ ballAnnulus →
      V.ncard = 6 →
      (∀ v w : V3, v ≠ w → v ∈ V → w ∈ V → {v, w} ∉ E → 2 * h0 ≤ dist v w) →
      (∀ v w : V3, {v, w} ∈ E → 2 ≤ dist v w ∧ dist v w ≤ 2 * h0) →
      dTame V.ncard ≤ tauFun V E FF := by
  intro V E FF hclf _hpack hball hcard hdiag hedge
  obtain ⟨v, hv, htau⟩ := convexLocalFan_card6_to_Poly6 hclf hball hcard hdiag hedge
  rw [hcard, htau]; unfold dTame; norm_num; linarith [poly6_std6_ge_0712 hv]

end Kepler.Text.Local.PentHexDirect
