/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: LpGeoQuadSupply, LpGeoD1Assembly
module

public import LeanPool.Kepler.LP.GeoCore.LpGeoQuadAtoms
public import LeanPool.Kepler.LP.GeoCore.LpGeoSplitFanAddDiag
public import LeanPool.Kepler.LP.GeoCore.LpGeoSplitFanAzim
public import LeanPool.Kepler.LP.GeoCore.LpModelSatX
public import LeanPool.Kepler.LP.M25.FamSupply3

/-! ### Section: `LpGeoQuadSupply` -/

@[expose] public section

section
namespace Kepler.Text.LP.GeoCore.Quad

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs lpIneqProp idsLpIneqs)
open Kepler.Text.LP.GeoCore.YBridge Kepler.Text.LP.GeoCore.Ineq106
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Bridge
open Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.ModelR2

/-! ## §1 `y4'_fan ≤ 4 h0` and the gate bound `dart4_y4'_hi` -/

/-- HOL `y4'_hi` (`lp_ineqs_proofs:2200` preamble): triangle inequality +
`norm_v` on the two endpoints (`y4' = dist w (σ_v w)`). -/
theorem y4pFan_le_4h0 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hsub : V ⊆ ballAnnulus) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    y4pFan V E d ≤ 4 * h0 := by
  have h1 : (2 : ℝ) ≤ ‖d.2‖ ∧ ‖d.2‖ ≤ 2 * h0 :=
    yk_norm_v hsub (yk_in_dart_inV hfan hd).2
  have hσ : (d.1, sigmaFan 0 V E d.1 d.2) ∈ dart1OfFan V E :=
    sigmaFan_mem_dart1_clean hfan hd
  have h2 : (2 : ℝ) ≤ ‖sigmaFan 0 V E d.1 d.2‖ ∧
      ‖sigmaFan 0 V E d.1 d.2‖ ≤ 2 * h0 :=
    yk_norm_v hsub (yk_in_dart_inV hfan hσ).2
  have hy : y4pFan V E d = dist d.2 (sigmaFan 0 V E d.1 d.2) :=
    (ys_eq_alt hfan hd).2.2.2.1
  rw [hy]
  calc dist d.2 (sigmaFan 0 V E d.1 d.2)
      ≤ ‖d.2‖ + ‖sigmaFan 0 V E d.1 d.2‖ := dist_le_norm_add_norm _ _
    _ ≤ 2 * h0 + 2 * h0 := add_le_add h1.2 h2.2
    _ = 4 * h0 := by ring

/-- HOL `dart4_y4'_hi` (`lp_ineqs_proofs:2219`): the `3287695934` gate
(`lpIneqStatement_122`) bounds the cross diagonal of a 4-dart by `4.37`. -/
theorem y4pFan_hi {V : Set V3} (hlpfan : LpFan V (ESTD V))
    (hlpineq : LpIneqs) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V (ESTD V))
    (h4 : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d).ncard = 4)
    (hb5 : y5Fan V (ESTD V) d ≤ 2.52) (hb6 : y6Fan d ≤ 2.52)
    (hb8 : y8Fan V (ESTD V) d ≤ 2.52) (hb9 : y9Fan V (ESTD V) d ≤ 2.52)
    (hge : 2.52 ≤ y4pFan V (ESTD V) d) :
    y4pFan V (ESTD V) d ≤ 4.37 := by
  by_contra hlt
  push Not at hlt
  have hfan : FAN 0 V (ESTD V) := hlpfan.1
  have hsub : V ⊆ ballAnnulus := hlpfan.2.2.2.1
  have hpack : Packing V := hlpfan.2.2.2.2
  have hh0 : (2 : ℝ) * h0 = 2.52 := by change (2 : ℝ) * 1.26 = 2.52; norm_num
  -- the gate at (y4' d, y9 d, y6 d, y4' (f d), y5 d, y8 d)
  have hst : Kepler.Assembly.lpIneqStatement_122 := hlpineq "3287695934" (by decide)
  have hle4 : y4pFan V (ESTD V) d ≤ 4 * h0 := y4pFan_le_4h0 hfan hsub hd
  have h9lo : (2 : ℝ) ≤ y9Fan V (ESTD V) d := y9_lo hfan hpack hd
  have h6lo : (2 : ℝ) ≤ y6Fan d := y6_lo hfan hpack hd
  have h5lo : (2 : ℝ) ≤ y5Fan V (ESTD V) d := y5_lo hfan hpack hd
  have h8lo : (2 : ℝ) ≤ y8Fan V (ESTD V) d := y8_lo hfan hpack hd
  -- the cross dart
  have hfd : fFanPairExt 0 V (ESTD V) d ∈ dart1OfFan V (ESTD V) :=
    yk_fd_in hfan hd
  have h4f : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face
      (fFanPairExt 0 V (ESTD V) d)).ncard = 4 := by
    have hmem1 : fFanPairExt 0 V (ESTD V) d ∈
        orbitMap (hypermapOfFanTl V (ESTD V) hlpfan.1).faceMap d := by
      refine ⟨1, ?_⟩
      rw [pow_one, faceMapTl_apply hd]
      simp only [fFanPairExt, ite_eq_left hd]
    have hEq := orbitMap_eq_of_mem
      (hypermapOfFanTl V (ESTD V) hlpfan.1).faceMap_permutes hmem1
    change (orbitMap (hypermapOfFanTl V (ESTD V) hlpfan.1).faceMap
      (fFanPairExt 0 V (ESTD V) d)).ncard = 4
    rw [hEq]
    exact h4
  have hge4f : (2.52 : ℝ) ≤ y4pFan V (ESTD V) (fFanPairExt 0 V (ESTD V) d) :=
    y4pFan_ge_252_of_card_gt_3 hlpfan hfd (by omega)
  have hle4f : y4pFan V (ESTD V) (fFanPairExt 0 V (ESTD V) d) ≤ 4 * h0 :=
    y4pFan_le_4h0 hfan hsub hfd
  have hgate := hst (y4pFan V (ESTD V) d) (y9Fan V (ESTD V) d) (y6Fan d)
    (y4pFan V (ESTD V) (fFanPairExt 0 V (ESTD V) d)) (y5Fan V (ESTD V) d)
    (y8Fan V (ESTD V) d)
    ⟨by linarith, hle4⟩
    ⟨by linarith [h9lo], by linarith [hb9, hh0]⟩
    ⟨by linarith [h6lo], by linarith [hb6, hh0]⟩
    ⟨by linarith [hge4f, hh0], by linarith [hle4f]⟩
    ⟨by linarith [h5lo], by linarith [hb5, hh0]⟩
    ⟨by linarith [h8lo], by linarith [hb8, hh0]⟩
  -- geometry: the same deltaY is nonnegative on the four points (w, w', u, v)
  obtain ⟨v, w⟩ := d
  have hwvE : {w, v} ∈ ESTD V := by rw [Set.pair_comm]; exact hd
  set w' : V3 := sigmaFan 0 V (ESTD V) v w with hw'_def
  set u : V3 := inverse1SigmaFan 0 V (ESTD V) w v with hu_def
  have hcyc := fan4_cycle hfan hd h4
  dsimp only at hcyc
  rw [← hu_def] at hcyc
  obtain ⟨-, hwu1, huw'1, hw'v1, hσvw, hσw'v, hx0, hx1, hx2, hx3⟩ := hcyc
  have hw'eq : inverse1SigmaFan 0 V (ESTD V) u w = w' := by
    rw [← hσvw]
  have hσwu : sigmaFan 0 V (ESTD V) w u = v := by
    have h := (INVERSE1_SIGMA_FAN hfan).2.1 v hwvE
    rwa [← hu_def] at h
  have hinvwu : Function.invFun (fFanPairExt 0 V (ESTD V)) (w, u) = (v, w) := by
    rw [yk_invFunFFanPairExt_apply hfan (w, u), ite_eq_left hwu1, hσwu]
  have hinvvw : Function.invFun (fFanPairExt 0 V (ESTD V)) (v, w) = (w', v) := by
    rw [yk_invFunFFanPairExt_apply hfan (v, w), ite_eq_left hd]
  have hy4p : y4pFan V (ESTD V) (v, w) = dist w w' := by
    rw [(ys_eq_alt hfan hd).2.2.2.1]
  have hy9 : y9Fan V (ESTD V) (v, w) = dist w u := by
    have h := y9_eq hfan hd (by simpa using h4)
    rw [← hu_def] at h
    exact h
  have hy6 : y6Fan (v, w) = dist w v := by
    change dist (v, w).1 (v, w).2 = dist w v
    exact dist_comm v w
  have hy4pf : y4pFan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)) = dist u v := by
    rw [(ys_eq_alt hfan hfd).2.2.2.1, hx0]
    change dist u (sigmaFan 0 V (ESTD V) w u) = dist u v
    rw [hσwu]
  have hy5 : y5Fan V (ESTD V) (v, w) = dist v w' := by
    change dist (Function.invFun (fFanPairExt 0 V (ESTD V)) (v, w)).1
      (Function.invFun (fFanPairExt 0 V (ESTD V)) (v, w)).2 = dist v w'
    rw [hinvvw]
    exact dist_comm w' v
  have hy8 : y8Fan V (ESTD V) (v, w) = dist w' u := by
    have h := (y78_eq hfan hd (by simpa using h4)).1
    rw [← hu_def, hw'eq] at h
    exact h
  have hpos : 0 ≤ deltaY (y4pFan V (ESTD V) (v, w)) (y9Fan V (ESTD V) (v, w))
      (y6Fan (v, w)) (y4pFan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
      (y5Fan V (ESTD V) (v, w)) (y8Fan V (ESTD V) (v, w)) := by
    have h := DELTA_Y_POS_4POINTS w w' u v
    rw [hy4p, hy9, hy6, hy4pf, hy5, hy8]
    rw [dist_comm v w']
    exact h
  exact absurd hgate (not_lt.mpr hpos)

/-! ## §2 B11 conditional: `tauq_cross_split` from `htauq` at `d` and `f d` -/

/-- Conditional `tauq_cross_split` (HOL `lp_ineqs_proofs:2132`): given the
`dart4_tauVEF_eq_tauq` identity at `d` and at `f d` (both equal `tauVEF` of the
same face), the cross-split follows by `dart4_yf_eq` and the full `S3` symmetry
of `taum` (`unfold taum solY lnazim; ring`).  Debt D1 (explicit premise). -/
theorem tauqCrossSplitOf {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4)
    (htauq_d : tauVEF_p2 V E ((hypermapOfFanTl V E hfan).face (v, w)) =
      tauq (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w)) (y4pFan V E (v, w))
        (y5Fan V E (v, w)) (y6Fan (v, w)) (y7Fan V E (v, w)) (y8Fan V E (v, w))
        (y9Fan V E (v, w)))
    (htauq_f : tauVEF_p2 V E ((hypermapOfFanTl V E hfan).face (v, w)) =
      tauq (y1Fan (fFanPairExt 0 V E (v, w))) (y2Fan (fFanPairExt 0 V E (v, w)))
        (y3Fan V E (fFanPairExt 0 V E (v, w))) (y4pFan V E (fFanPairExt 0 V E (v, w)))
        (y5Fan V E (fFanPairExt 0 V E (v, w))) (y6Fan (fFanPairExt 0 V E (v, w)))
        (y7Fan V E (fFanPairExt 0 V E (v, w))) (y8Fan V E (fFanPairExt 0 V E (v, w)))
        (y9Fan V E (fFanPairExt 0 V E (v, w)))) :
    tauq (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w)) (y4pFan V E (v, w))
        (y5Fan V E (v, w)) (y6Fan (v, w)) (y7Fan V E (v, w)) (y8Fan V E (v, w))
        (y9Fan V E (v, w))
      = taum (y1Fan (v, w)) (y3Fan V E (v, w)) (y7Fan V E (v, w))
          (y8Fan V E (v, w)) (y4pFan V E (fFanPairExt 0 V E (v, w))) (y5Fan V E (v, w))
        + taum (y1Fan (v, w)) (y2Fan (v, w)) (y7Fan V E (v, w))
          (y9Fan V E (v, w)) (y4pFan V E (fFanPairExt 0 V E (v, w))) (y6Fan (v, w)) := by
  set f := fFanPairExt 0 V E (v, w) with hf
  obtain ⟨hyf1, hyf2, hyf3, hyf5, hyf6, hyf7, hyf8, hyf9⟩ := dart4_yf_eq hfan hd h4
  have h12 : tauq (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w)) (y4pFan V E (v, w))
      (y5Fan V E (v, w)) (y6Fan (v, w)) (y7Fan V E (v, w)) (y8Fan V E (v, w))
      (y9Fan V E (v, w))
      = tauq (y1Fan f) (y2Fan f) (y3Fan V E f) (y4pFan V E f) (y5Fan V E f)
        (y6Fan f) (y7Fan V E f) (y8Fan V E f) (y9Fan V E f) :=
    htauq_d.symm.trans htauq_f
  have hq : tauq (y1Fan f) (y2Fan f) (y3Fan V E f) (y4pFan V E f) (y5Fan V E f)
      (y6Fan f) (y7Fan V E f) (y8Fan V E f) (y9Fan V E f)
      = taum (y2Fan (v, w)) (y7Fan V E (v, w)) (y1Fan (v, w)) (y4pFan V E f)
          (y6Fan (v, w)) (y9Fan V E (v, w))
        + taum (y3Fan V E (v, w)) (y7Fan V E (v, w)) (y1Fan (v, w)) (y4pFan V E f)
          (y5Fan V E (v, w)) (y8Fan V E (v, w)) := by
    unfold tauq
    rw [hyf1, hyf2, hyf3, hyf5, hyf6, hyf7, hyf8, hyf9]
  have hsA : taum (y2Fan (v, w)) (y7Fan V E (v, w)) (y1Fan (v, w)) (y4pFan V E f)
      (y6Fan (v, w)) (y9Fan V E (v, w))
      = taum (y1Fan (v, w)) (y2Fan (v, w)) (y7Fan V E (v, w)) (y9Fan V E (v, w))
        (y4pFan V E f) (y6Fan (v, w)) := by
    unfold taum solY lnazim
    ring
  have hsB : taum (y3Fan V E (v, w)) (y7Fan V E (v, w)) (y1Fan (v, w)) (y4pFan V E f)
      (y5Fan V E (v, w)) (y8Fan V E (v, w))
      = taum (y1Fan (v, w)) (y3Fan V E (v, w)) (y7Fan V E (v, w)) (y8Fan V E (v, w))
        (y4pFan V E f) (y5Fan V E (v, w)) := by
    unfold taum solY lnazim
    ring
  rw [h12, hq, hsA, hsB]
  ring

/-! ## §3 D1: `ineq119_tauVEF` (conditional on `hsplit` + `htauq_d` + `htauq_f`) -/

/-- HOL `ineq119_tauVEF` (`lp_ineqs_quads.vhl:63`): the 4-dart quad inequality
for `ineq119`, CONDITIONAL on the debt-D1 geometric identities `hsplit`
(`dart4_azim_cross_split`) and `htauq_{d,f}` (`dart4_tauVEF_eq_tauq`). -/
theorem ineq119TauVEF {V : Set V3} (hlpfan : LpFan V (ESTD V))
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : Kepler.Text.lp_main_estimate)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V (ESTD V))
    (h4 : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v, w)).ncard = 4)
    (hb5 : y5Fan V (ESTD V) (v, w) ≤ 2.52) (hb6 : y6Fan (v, w) ≤ 2.52)
    (hb8 : y8Fan V (ESTD V) (v, w) ≤ 2.52) (hb9 : y9Fan V (ESTD V) (v, w) ≤ 2.52)
    (htauq : tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v, w)) =
      tauq (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V (ESTD V) (v, w))
        (y4pFan V (ESTD V) (v, w)) (y5Fan V (ESTD V) (v, w)) (y6Fan (v, w))
        (y7Fan V (ESTD V) (v, w)) (y8Fan V (ESTD V) (v, w)) (y9Fan V (ESTD V) (v, w)))
    (htauq_f : tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v, w)) =
      tauq (y1Fan (fFanPairExt 0 V (ESTD V) (v, w)))
        (y2Fan (fFanPairExt 0 V (ESTD V) (v, w)))
        (y3Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
        (y4pFan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
        (y5Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
        (y6Fan (fFanPairExt 0 V (ESTD V) (v, w)))
        (y7Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
        (y8Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
        (y9Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w))))
    (hsplit : azimDart V (ESTD V) (v, w) =
      dihY (y1Fan (v, w)) (y3Fan V (ESTD V) (v, w)) (y7Fan V (ESTD V) (v, w))
          (y8Fan V (ESTD V) (v, w)) (y4pFan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
          (y5Fan V (ESTD V) (v, w))
        + dihY (y1Fan (v, w)) (y2Fan (v, w)) (y7Fan V (ESTD V) (v, w))
          (y9Fan V (ESTD V) (v, w)) (y4pFan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
          (y6Fan (v, w))) :
    tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v, w))
      - 0.453 * azimDart V (ESTD V) (v, w) + 0.777 ≥ 0 := by
  let _ := hb5
  let _ := hb6
  have hfan : FAN 0 V (ESTD V) := hlpfan.1
  have hfs : FullySurrounded V (ESTD V) := hlpfan.2.1
  have hsub : V ⊆ ballAnnulus := hlpfan.2.2.2.1
  have hpack : Packing V := hlpfan.2.2.2.2
  have hh0 : (2 : ℝ) * h0 = 2.52 := by change (2 : ℝ) * 1.26 = 2.52; norm_num
  set f := fFanPairExt 0 V (ESTD V) (v, w) with hf
  set c : ℝ := y4pFan V (ESTD V) f with hc
  have hfd : f ∈ dart1OfFan V (ESTD V) := yk_fd_in hfan hd
  have h4f : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face f).ncard = 4 := by
    have hmem1 : f ∈ orbitMap (hypermapOfFanTl V (ESTD V) hlpfan.1).faceMap (v, w) := by
      refine ⟨1, ?_⟩
      rw [pow_one, faceMapTl_apply hd]
      show fFanPair 0 V (ESTD V) (v, w) = f
      rw [hf]
      simp only [fFanPairExt, ite_eq_left hd]
    have hEq := orbitMap_eq_of_mem
      (hypermapOfFanTl V (ESTD V) hlpfan.1).faceMap_permutes hmem1
    change (orbitMap (hypermapOfFanTl V (ESTD V) hlpfan.1).faceMap f).ncard = 4
    rw [hEq]
    exact h4
  have hcge : (2.52 : ℝ) ≤ c := y4pFan_ge_252_of_card_gt_3 hlpfan hfd (by omega)
  have hcle : c ≤ 4 * h0 := y4pFan_le_4h0 hfan hsub hfd
  have hcross := tauqCrossSplitOf hfan hd h4 htauq htauq_f
  -- fan4 / y-dictionary data
  set u : V3 := inverse1SigmaFan 0 V (ESTD V) w v with hu_def
  set w' : V3 := inverse1SigmaFan 0 V (ESTD V) u w with hw'_def
  have hcyc := fan4_cycle hfan hd h4
  dsimp only at hcyc
  rw [← hu_def] at hcyc
  obtain ⟨-, hwu1, huw'1, hw'v1, hσvw0, hσw'v0, hx0, hx1, hx2, hx3⟩ := hcyc
  have hσvw : sigmaFan 0 V (ESTD V) v w = w' := by
    rw [hw'_def]; exact hσvw0
  have hfw : f = (w, u) := hf.trans hx0
  have hfdu : (w, u) ∈ dart1OfFan V (ESTD V) := by rw [← hfw]; exact hfd
  have hσwu : sigmaFan 0 V (ESTD V) w u = v := by
    have h := (INVERSE1_SIGMA_FAN hfan).2.1 v (by rw [Set.pair_comm]; exact hd)
    rwa [← hu_def] at h
  have hc_eq : c = dist u v := by
    rw [hc, hfw]
    rw [(ys_eq_alt hfan hfdu).2.2.2.1, hσwu]
  have hy7 : y7Fan V (ESTD V) (v, w) = ‖u‖ := (y78_eq hfan hd h4).2
  have hy8 : y8Fan V (ESTD V) (v, w) = dist w' u := (y78_eq hfan hd h4).1
  have hy9 : y9Fan V (ESTD V) (v, w) = dist w u := by
    have h := y9_eq hfan hd h4
    dsimp only at h
    rw [← hu_def] at h
    exact h
  obtain ⟨y1e, y2e, y3e, y4pe, y5e, y6e⟩ := ys_eq hfan hd
  have hy5' : y5Fan V (ESTD V) (v, w) = dist v w' := by
    rw [y5e, hσvw]
  have hy3' : y3Fan V (ESTD V) (v, w) = ‖w'‖ := by
    rw [y3e, hσvw]
  have hy4' : y4pFan V (ESTD V) (v, w) = dist w w' := by
    rw [y4pe, hσvw]
  -- boxes
  have b1 : (2 : ℝ) ≤ y1Fan (v, w) ∧ y1Fan (v, w) ≤ 2 * h0 :=
    ⟨y1_lo hfan hsub hd, y1_hi hfan hsub hd⟩
  have b2 : (2 : ℝ) ≤ y2Fan (v, w) ∧ y2Fan (v, w) ≤ 2 * h0 :=
    ⟨y2_lo hfan hsub hd, y2_hi hfan hsub hd⟩
  have b3 : (2 : ℝ) ≤ y3Fan V (ESTD V) (v, w) ∧ y3Fan V (ESTD V) (v, w) ≤ 2 * h0 :=
    ⟨y3_lo hfan hsub hd, y3_hi hfan hsub hd⟩
  have b5 : (2 : ℝ) ≤ y5Fan V (ESTD V) (v, w) ∧ y5Fan V (ESTD V) (v, w) ≤ 2 * h0 :=
    ⟨y5_lo hfan hpack hd, y5_hi_std2 hfan rfl hd⟩
  have b6 : (2 : ℝ) ≤ y6Fan (v, w) ∧ y6Fan (v, w) ≤ 2 * h0 :=
    ⟨y6_lo hfan hpack hd, y6_hi_std2 rfl hd⟩
  have b7 : (2 : ℝ) ≤ y7Fan V (ESTD V) (v, w) ∧ y7Fan V (ESTD V) (v, w) ≤ 2 * h0 :=
    ⟨y7_lo hfan hsub hd, y7_hi hfan hsub hd⟩
  have b8 : (2 : ℝ) ≤ y8Fan V (ESTD V) (v, w) ∧ y8Fan V (ESTD V) (v, w) ≤ 2 * h0 :=
    ⟨y8_lo hfan hpack hd, by linarith [hb8, hh0]⟩
  have b9 : (2 : ℝ) ≤ y9Fan V (ESTD V) (v, w) ∧ y9Fan V (ESTD V) (v, w) ≤ 2 * h0 :=
    ⟨y9_lo hfan hpack hd, by linarith [hb9, hh0]⟩
  by_cases hc301 : 3.01 ≤ c
  · -- branch: apply C3
    have hC3 := quad3862621143Revised hlpineq c (y1Fan (v, w)) (y2Fan (v, w))
      (y3Fan V (ESTD V) (v, w)) (y5Fan V (ESTD V) (v, w)) (y6Fan (v, w))
      (y7Fan V (ESTD V) (v, w)) (y8Fan V (ESTD V) (v, w)) (y9Fan V (ESTD V) (v, w))
      ⟨hc301, hcle⟩ b1 b2 b3 b5 b6 b7 b8 b9
    rcases hC3 with hq | hcomb | hδ1 | hδ2
    · -- (a) tq < 0.206 contradicts 0.206 <= tauVEF = tq
      have hge := ineq_tau4_tauVEF_std V hlpfan hmain.1 (v, w)
        ⟨mem_dartsTl hd, h4⟩
      rw [htauq] at hge
      linarith
    · -- (b) combination > 0
      rw [htauq, hcross, hsplit]
      linarith
    · -- (c) delta1 < 0 contradicts DELTA_Y_POS on (0, w, u, v)
      exfalso
      have hpos : 0 ≤ deltaY (y1Fan (v, w)) (y2Fan (v, w)) (y7Fan V (ESTD V) (v, w))
          (y9Fan V (ESTD V) (v, w)) c (y6Fan (v, w)) := by
        have h := DELTA_Y_POS_4POINTS (0 : V3) w u v
        rw [dist_zero_left, dist_zero_left, dist_zero_left, ← hc_eq] at h
        rw [show ‖w‖ = y2Fan (v, w) from rfl,
            show ‖u‖ = y7Fan V (ESTD V) (v, w) from hy7.symm,
            show ‖v‖ = y1Fan (v, w) from rfl,
            show dist w v = y6Fan (v, w) from by rw [y6e, dist_comm],
            show dist w u = y9Fan V (ESTD V) (v, w) from hy9.symm] at h
        have hp : deltaY (y2Fan (v, w)) (y7Fan V (ESTD V) (v, w)) (y1Fan (v, w))
            c (y6Fan (v, w)) (y9Fan V (ESTD V) (v, w))
            = deltaY (y1Fan (v, w)) (y2Fan (v, w)) (y7Fan V (ESTD V) (v, w))
              (y9Fan V (ESTD V) (v, w)) c (y6Fan (v, w)) := by
          unfold deltaY deltaX; ring_nf
        rwa [hp] at h
      linarith
    · -- (d) delta2 < 0 contradicts DELTA_Y_POS on (0, v, w', u)
      exfalso
      have hpos : 0 ≤ deltaY (y1Fan (v, w)) (y3Fan V (ESTD V) (v, w))
          (y7Fan V (ESTD V) (v, w)) (y8Fan V (ESTD V) (v, w)) c
          (y5Fan V (ESTD V) (v, w)) := by
        have h := DELTA_Y_POS_4POINTS (0 : V3) v w' u
        rw [dist_zero_left, dist_zero_left, dist_zero_left] at h
        rw [show ‖v‖ = y1Fan (v, w) from rfl,
            show ‖w'‖ = y3Fan V (ESTD V) (v, w) from hy3'.symm,
            show ‖u‖ = y7Fan V (ESTD V) (v, w) from hy7.symm,
            show dist w' u = y8Fan V (ESTD V) (v, w) from hy8.symm,
            show dist v u = c from by rw [dist_comm, ← hc_eq],
            show dist v w' = y5Fan V (ESTD V) (v, w) from hy5'.symm] at h
        exact h
      linarith
  · push Not at hc301
    -- branch c <= 3.01: side row 098 twice
    have hside := (hlpineq "3862621143 side" (by decide) :
      Kepler.Assembly.lpIneqStatement_098)
    have hbox5 : (2 * h0 : ℝ) ≤ c ∧ c ≤ 3.01 :=
      ⟨by linarith [hcge, hh0], hc301.le⟩
    have h1s := hside (y1Fan (v, w)) (y3Fan V (ESTD V) (v, w))
      (y7Fan V (ESTD V) (v, w)) (y8Fan V (ESTD V) (v, w)) c (y5Fan V (ESTD V) (v, w))
      b1 b3 b7 b8 hbox5 b5
    have h2s := hside (y1Fan (v, w)) (y2Fan (v, w)) (y7Fan V (ESTD V) (v, w))
      (y9Fan V (ESTD V) (v, w)) c (y6Fan (v, w)) b1 b2 b7 b9 hbox5 b6
    rw [htauq, hcross, hsplit]
    linarith

/-! ## §4 D3: `ineq120_tauVEF` (conditional on `htauq_d` only) -/

/-- HOL `ineq120_tauVEF` (`lp_ineqs_quads.vhl:169`): the 4-dart quad inequality
for `ineq120`, CONDITIONAL on `htauq_d` (`dart4_tauVEF_eq_tauq`, debt D1). -/
theorem ineq120TauVEF {V : Set V3} (hlpfan : LpFan V (ESTD V))
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : Kepler.Text.lp_main_estimate)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V (ESTD V))
    (h4 : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v, w)).ncard = 4)
    (hb5 : y5Fan V (ESTD V) (v, w) ≤ 2.52) (hb6 : y6Fan (v, w) ≤ 2.52)
    (hb8 : y8Fan V (ESTD V) (v, w) ≤ 2.52) (hb9 : y9Fan V (ESTD V) (v, w) ≤ 2.52)
    (htauq : tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v, w)) =
      tauq (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V (ESTD V) (v, w))
        (y4pFan V (ESTD V) (v, w)) (y5Fan V (ESTD V) (v, w)) (y6Fan (v, w))
        (y7Fan V (ESTD V) (v, w)) (y8Fan V (ESTD V) (v, w)) (y9Fan V (ESTD V) (v, w))) :
    tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v, w))
      + 0.7573 * azimDart V (ESTD V) (v, w) - 1.433 ≥ 0 := by
  have hfan : FAN 0 V (ESTD V) := hlpfan.1
  have hfs : FullySurrounded V (ESTD V) := hlpfan.2.1
  have hsub : V ⊆ ballAnnulus := hlpfan.2.2.2.1
  have hpack : Packing V := hlpfan.2.2.2.2
  have hh0 : (2 : ℝ) * h0 = 2.52 := by change (2 : ℝ) * 1.26 = 2.52; norm_num
  have hcge : (2.52 : ℝ) ≤ y4pFan V (ESTD V) (v, w) :=
    y4pFan_ge_252_of_card_gt_3 hlpfan hd (by omega)
  have hchi : y4pFan V (ESTD V) (v, w) ≤ 4.37 :=
    y4pFan_hi hlpfan hlpineq hd h4 hb5 hb6 hb8 hb9 hcge
  have b1 : (2 : ℝ) ≤ y1Fan (v, w) ∧ y1Fan (v, w) ≤ 2 * h0 :=
    ⟨y1_lo hfan hsub hd, y1_hi hfan hsub hd⟩
  have b2 : (2 : ℝ) ≤ y2Fan (v, w) ∧ y2Fan (v, w) ≤ 2 * h0 :=
    ⟨y2_lo hfan hsub hd, y2_hi hfan hsub hd⟩
  have b3 : (2 : ℝ) ≤ y3Fan V (ESTD V) (v, w) ∧ y3Fan V (ESTD V) (v, w) ≤ 2 * h0 :=
    ⟨y3_lo hfan hsub hd, y3_hi hfan hsub hd⟩
  have b5 : (2 : ℝ) ≤ y5Fan V (ESTD V) (v, w) ∧ y5Fan V (ESTD V) (v, w) ≤ 2 * h0 :=
    ⟨y5_lo hfan hpack hd, y5_hi_std2 hfan rfl hd⟩
  have b6 : (2 : ℝ) ≤ y6Fan (v, w) ∧ y6Fan (v, w) ≤ 2 * h0 :=
    ⟨y6_lo hfan hpack hd, y6_hi_std2 rfl hd⟩
  have b7 : (2 : ℝ) ≤ y7Fan V (ESTD V) (v, w) ∧ y7Fan V (ESTD V) (v, w) ≤ 2 * h0 :=
    ⟨y7_lo hfan hsub hd, y7_hi hfan hsub hd⟩
  have b8 : (2 : ℝ) ≤ y8Fan V (ESTD V) (v, w) ∧ y8Fan V (ESTD V) (v, w) ≤ 2 * h0 :=
    ⟨y8_lo hfan hpack hd, by linarith [hb8, hh0]⟩
  have b9 : (2 : ℝ) ≤ y9Fan V (ESTD V) (v, w) ∧ y9Fan V (ESTD V) (v, w) ≤ 2 * h0 :=
    ⟨y9_lo hfan hpack hd, by linarith [hb9, hh0]⟩
  have b4 : (2 * h0 : ℝ) ≤ y4pFan V (ESTD V) (v, w) ∧ y4pFan V (ESTD V) (v, w) ≤ 4.37 :=
    ⟨by linarith [hcge, hh0], hchi⟩
  have hC1 := quad4240815464A hlpineq (y1Fan (v, w)) (y2Fan (v, w))
    (y3Fan V (ESTD V) (v, w)) (y4pFan V (ESTD V) (v, w)) (y5Fan V (ESTD V) (v, w))
    (y6Fan (v, w)) (y7Fan V (ESTD V) (v, w)) (y8Fan V (ESTD V) (v, w))
    (y9Fan V (ESTD V) (v, w)) b1 b2 b3 b4 b5 b6 b7 b8 b9
  rcases hC1 with hq | htri | hcomb | hδ
  · have hge := ineq_tau4_tauVEF_std V hlpfan hmain.1 (v, w) ⟨mem_dartsTl hd, h4⟩
    rw [htauq] at hge
    linarith
  · -- triangle inequality: y4' <= y2 + y3
    exfalso
    have hy2 : y2Fan (v, w) = ‖w‖ := rfl
    have hy3 : y3Fan V (ESTD V) (v, w) = ‖sigmaFan 0 V (ESTD V) v w‖ :=
      (ys_eq hfan hd).2.2.1
    have hy4 : y4pFan V (ESTD V) (v, w) = dist w (sigmaFan 0 V (ESTD V) v w) :=
      (ys_eq hfan hd).2.2.2.1
    rw [hy2, hy3, hy4] at htri
    have htri' : dist w (sigmaFan 0 V (ESTD V) v w)
        ≤ ‖w‖ + ‖sigmaFan 0 V (ESTD V) v w‖ := dist_le_norm_add_norm _ _
    linarith
  · -- (c) directly gives the goal
    rw [htauq, azimDart_eq_dihY_clean hfan hfs hd]
    linarith
  · -- (d) delta < 0 contradicts DELTA_Y_POS on (0,v,w,sigma)
    exfalso
    have hpos : 0 ≤ deltaY (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V (ESTD V) (v, w))
        (y4pFan V (ESTD V) (v, w)) (y5Fan V (ESTD V) (v, w)) (y6Fan (v, w)) := by
      obtain ⟨y1e, y2e, y3e, y4pe, y5e, y6e⟩ := ys_eq hfan hd
      have h := DELTA_Y_POS_4POINTS (0 : V3) v w (sigmaFan 0 V (ESTD V) v w)
      rw [dist_zero_left, dist_zero_left, dist_zero_left] at h
      rw [show ‖v‖ = y1Fan (v, w) from y1e.symm,
          show ‖w‖ = y2Fan (v, w) from y2e.symm,
          show ‖sigmaFan 0 V (ESTD V) v w‖ = y3Fan V (ESTD V) (v, w) from y3e.symm,
          show dist w (sigmaFan 0 V (ESTD V) v w) = y4pFan V (ESTD V) (v, w) from y4pe.symm,
          show dist v (sigmaFan 0 V (ESTD V) v w) = y5Fan V (ESTD V) (v, w) from y5e.symm,
          show dist v w = y6Fan (v, w) from y6e.symm] at h
      exact h
    linarith

/-! ## §5 Model-row supplies (`ineq118`/`ineq119`/`ineq120`, E1–E3)

`ineq119`/`ineq120` consume the conditional ports D1/D3 above with the D1 geo
identities kept as EXPLICIT premises (`htauq`/`htauq_f`/`hsplit`) — decision A,
2026-12-10.  `ineq118` consumes the landed M25 row bridge
`mSatRX_ineq118_of_diag3`; its `hnonedge` premise is discharged by
`quad_diags_imp` + the two fan-level diagonal bounds. -/

/-- E1: `ineq119` model-row supply from the `dart_std4` 4-bound box
(`dartStd4Box`, V1 guard) plus the explicit debt-D1 geo interface.
This theorem does NOT claim D1 closed. -/
theorem mSatRX_ineq119_supply (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : Kepler.Text.lp_main_estimate)
    {i : Nat} (hi : i ∈ famIndicesX ctx.gdata (.inl .ineq119))
    (hbox : dartStd4Box ctx.gdata ctx.P i)
    (htauq : tauVEF_p2 ctx.V ctx.E
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 4 i)))
      = tauq (y1Fan (ctx.g (dk ctx.gdata 4 i)))
          (y2Fan (ctx.g (dk ctx.gdata 4 i)))
          (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
          (y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
          (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
          (y6Fan (ctx.g (dk ctx.gdata 4 i)))
          (y7Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
          (y8Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
          (y9Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i))))
    (htauq_f : tauVEF_p2 ctx.V ctx.E
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 4 i)))
      = tauq (y1Fan (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i))))
          (y2Fan (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i))))
          (y3Fan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i))))
          (y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i))))
          (y5Fan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i))))
          (y6Fan (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i))))
          (y7Fan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i))))
          (y8Fan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i))))
          (y9Fan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))))
    (hsplit : azimDart ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i))
      = dihY (y1Fan (ctx.g (dk ctx.gdata 4 i)))
            (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
            (y7Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
            (y8Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
            (y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i))))
            (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
        + dihY (y1Fan (ctx.g (dk ctx.gdata 4 i)))
            (y2Fan (ctx.g (dk ctx.gdata 4 i)))
            (y7Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
            (y9Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
            (y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i))))
            (y6Fan (ctx.g (dk ctx.gdata 4 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.inl .ineq119) i) := by
  have hd4 := ctx.g_dk_mem_dartsK hi
  rcases ctx with ⟨V, E, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
  dsimp only at hE hd4 htauq htauq_f hsplit hbox ⊢
  subst hE
  obtain ⟨hdarts, hcard⟩ := hd4
  set d : V3 × V3 := g (dk ⟨L⟩ 4 i) with hd
  have hd1 : d ∈ dart1OfFan V (ESTD V) := by
    rw [hd]; exact dartsTl_mem hdarts
  have h4 : ((hypermapOfFanTl V (ESTD V) hfan).face d).ncard = 4 := by
    rw [hd]; exact hcard
  have hb := hbox
  dsimp only [dartStd4Box] at hb
  obtain ⟨hb5, hb6, hb8, hb9⟩ := hb
  have hq := ineq119TauVEF (V := V) hlpfan hlpineq hmain
    (v := d.1) (w := d.2) hd1 h4 hb5 hb6 hb8 hb9 htauq htauq_f hsplit
  have h0206 : (0.206 : ℝ) ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hfan).face d) :=
    ineq_tau4_tauVEF_std V hlpfan hmain.1 d ⟨mem_dartsTl hd1, h4⟩
  have htau_nn : 0 ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hfan).face d) :=
    le_trans (by norm_num) h0206
  exact mSatRX_ineq119_of_quad
    ⟨V, ESTD V, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
    hi htau_nn hq

/-- E2: `ineq120` model-row supply (same `dartStd4Box` guard; debt-D1
`htauq` only, `hsplit` is not needed by `ineq120`).  Does NOT claim D1 closed. -/
theorem mSatRX_ineq120_supply (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : Kepler.Text.lp_main_estimate)
    {i : Nat} (hi : i ∈ famIndicesX ctx.gdata (.inl .ineq120))
    (hbox : dartStd4Box ctx.gdata ctx.P i)
    (htauq : tauVEF_p2 ctx.V ctx.E
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 4 i)))
      = tauq (y1Fan (ctx.g (dk ctx.gdata 4 i)))
          (y2Fan (ctx.g (dk ctx.gdata 4 i)))
          (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
          (y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
          (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
          (y6Fan (ctx.g (dk ctx.gdata 4 i)))
          (y7Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
          (y8Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
          (y9Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.inl .ineq120) i) := by
  have hd4 := ctx.g_dk_mem_dartsK hi
  rcases ctx with ⟨V, E, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
  dsimp only at hE hd4 htauq hbox ⊢
  subst hE
  obtain ⟨hdarts, hcard⟩ := hd4
  set d : V3 × V3 := g (dk ⟨L⟩ 4 i) with hd
  have hd1 : d ∈ dart1OfFan V (ESTD V) := by
    rw [hd]; exact dartsTl_mem hdarts
  have h4 : ((hypermapOfFanTl V (ESTD V) hfan).face d).ncard = 4 := by
    rw [hd]; exact hcard
  have hb := hbox
  dsimp only [dartStd4Box] at hb
  obtain ⟨hb5, hb6, hb8, hb9⟩ := hb
  have hq := ineq120TauVEF (V := V) hlpfan hlpineq hmain
    (v := d.1) (w := d.2) hd1 h4 hb5 hb6 hb8 hb9 htauq
  have h0206 : (0.206 : ℝ) ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hfan).face d) :=
    ineq_tau4_tauVEF_std V hlpfan hmain.1 d ⟨mem_dartsTl hd1, h4⟩
  have htau_nn : 0 ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hfan).face d) :=
    le_trans (by norm_num) h0206
  exact mSatRX_ineq120_of_quad
    ⟨V, ESTD V, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
    hi htau_nn hq

/-- E3: `ineq118` model-row supply from the fan-level diagonal bounds
`3 ≤ y4' d` and `3 ≤ y4' (f d)` (the `dart4_diag3_b` guard's lower half;
the HOL guard's four upper bounds are subsumed by `Packing` via
`yk6_local_std` on this route).  Consumes the landed M25 bridge
`mSatRX_ineq118_of_diag3` with `hnonedge` discharged by `quad_diags_imp`. -/
theorem mSatRX_ineq118_supply (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hmain : Kepler.Text.lp_main_estimate) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .ineq118)
    (hy4 : (3 : ℝ) ≤ y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
    (hy4f : (3 : ℝ) ≤ y4pFan ctx.V ctx.E
      (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata .ineq118 i) := by
  refine Kepler.Text.LP.M25.FamSupply3.mSatRX_ineq118_of_diag3 ctx hE hmain hi ?_
  intro a b hab ha hb hne
  set d : V3 × V3 := ctx.g (dk ctx.gdata 4 i) with hd
  set u : V3 := inverse1SigmaFan 0 ctx.V ctx.E d.2 d.1 with hu
  set w' : V3 := inverse1SigmaFan 0 ctx.V ctx.E u d.2 with hw'
  have hd4 := ctx.g_dk_mem_dartsK hi
  obtain ⟨hdarts, hcard⟩ := hd4
  have hd1 : d ∈ dart1OfFan ctx.V ctx.E := by
    rw [hd]; exact dartsTl_mem hdarts
  have h4 : ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face d).ncard = 4 := by
    rw [hd]; exact hcard
  obtain ⟨hFace, hwu1, -, -, hσvw, -, hx0, -, -, -⟩ :=
    fan4_cycle (v := d.1) (w := d.2) ctx.hfan hd1 h4
  rw [← hu, ← hw'] at hFace
  have hq := quad_diags_imp (v := d.1) (w := d.2) ctx.hfan hd1 h4 hab ha hb hne
  rw [← hu, ← hw'] at hq
  have hσwu : sigmaFan 0 ctx.V ctx.E d.2 u = d.1 := by
    have h := (INVERSE1_SIGMA_FAN ctx.hfan).2.1 d.1 (by rw [Set.pair_comm]; exact hd1)
    rwa [← hu] at h
  have hy4' : (3 : ℝ) ≤ y4pFan ctx.V ctx.E (d.1, d.2) := hy4
  have hy4dist : (3 : ℝ) ≤ dist d.2 w' := by
    have h := (ys_eq (v := d.1) (w := d.2) ctx.hfan hd1).2.2.2.1
    rw [hσvw] at h
    linarith
  have hy4f' : (3 : ℝ) ≤ y4pFan ctx.V ctx.E (d.2, u) := by
    have hx0' : fFanPairExt 0 ctx.V ctx.E d = (d.2, u) := hx0
    rw [← hx0']
    exact hy4f
  have hy4fdist : (3 : ℝ) ≤ dist u d.1 := by
    have h := (ys_eq (v := d.2) (w := u) ctx.hfan hwu1).2.2.2.1
    rw [hσwu] at h
    linarith
  rcases hq with (hq1 | hq1) | (hq1 | hq1)
  · have h1 : a = d.2 := congrArg Prod.fst hq1
    have h2 : b = w' := congrArg Prod.snd hq1
    rw [h1, h2]; exact hy4dist
  · have h1 : a = w' := congrArg Prod.fst hq1
    have h2 : b = d.2 := congrArg Prod.snd hq1
    rw [h1, h2, dist_comm]; exact hy4dist
  · have h1 : a = d.1 := congrArg Prod.fst hq1
    have h2 : b = u := congrArg Prod.snd hq1
    rw [h1, h2, dist_comm]; exact hy4fdist
  · have h1 : a = u := congrArg Prod.fst hq1
    have h2 : b = d.1 := congrArg Prod.snd hq1
    rw [h1, h2]; exact hy4fdist


end Kepler.Text.LP.GeoCore.Quad
end

/-! ### Section: `LpGeoD1Assembly` -/
section
namespace Kepler.Text.LP.GeoCore.SplitFan

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Text.LP.GeoCore.YBridge Kepler.Text.LP.GeoCore.Quad
open Kepler.Text.LP.GeoCore.Point

/-! ## §0 Private helpers -/

/-- The three `azimDart = dihY` values on a 3-dart face. -/
private theorem dart3_three_azims' {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {v w : V3} (hd3 : (v, w) ∈ dartsK 3 (hypermapOfFanTl V E hfan)) :
    let u := sigmaFan 0 V E v w
    let y1 := y1Fan (v, w); let y2 := y2Fan (v, w); let y3 := y3Fan V E (v, w)
    let y4 := y4Fan V E (v, w); let y5 := y5Fan V E (v, w); let y6 := y6Fan (v, w)
    (hypermapOfFanTl V E hfan).face (v, w) = {(v, w), (w, u), (u, v)} ∧
    (v, w) ≠ (w, u) ∧ (v, w) ≠ (u, v) ∧ (w, u) ≠ (u, v) ∧
    azimDart V E (v, w) = dihY y1 y2 y3 y4 y5 y6 ∧
    azimDart V E (w, u) = dihY y2 y3 y1 y5 y6 y4 ∧
    azimDart V E (u, v) = dihY y3 y1 y2 y6 y4 y5 := by
  have hd1 : (v, w) ∈ dart1OfFan V E := dartsTl_mem hd3.1
  obtain ⟨hfeq, hσw, hσu, hwu, huv⟩ := fan3_cycle hfan hd1 hd3.2
  obtain ⟨h1, h2, h3, h4p, h5, h6⟩ := ys_eq hfan hd1
  have h4 : y4Fan V E (v, w) = dist w (sigmaFan 0 V E v w) := by
    rw [← y4p_eq_y4 hfan hd3, h4p]
  have hne1 : v ≠ w := edge_ne_of_fan hfan hd1
  have hne2 : w ≠ sigmaFan 0 V E v w := edge_ne_of_fan hfan hwu
  have hne3 : sigmaFan 0 V E v w ≠ v := edge_ne_of_fan hfan huv
  refine ⟨hfeq, fun h => hne1 (congrArg Prod.fst h), fun h => hne3 (congrArg Prod.fst h).symm,
    fun h => hne2 (congrArg Prod.fst h), ?_, ?_, ?_⟩
  · rw [azimDart_eq_dihV_clean hfan hfs hd1, dihV_eq_dihY_clean hfan hd1, h1, h2, h3, h4, h5, h6]
  · rw [azimDart_eq_dihV_clean hfan hfs hwu, dihV_eq_dihY_clean hfan hwu, hσw,
        h1, h2, h3, h4, h5, h6, dist_comm (sigmaFan 0 V E v w) v, dist_comm w v]
  · rw [azimDart_eq_dihV_clean hfan hfs huv, dihV_eq_dihY_clean hfan huv, hσu,
        h1, h2, h3, h4, h5, h6, dist_comm (sigmaFan 0 V E v w) w, dist_comm (sigmaFan 0 V E v w) v]

/-- `f (σ_e e.1, e.1) = e` on a dart. -/
private theorem fFanPairExt_apply_invFun {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {e : V3 × V3} (he : e ∈ dart1OfFan V E) :
    fFanPairExt 0 V E (sigmaFan 0 V E e.1 e.2, e.1) = e := by
  have hmemV := FAN_in_setOfEdge 0 V E e.1 e.2 hfan he
  have hsoe : e.2 ∈ setOfEdge e.1 V E := hmemV.2.2.1
  have hs : sigmaFan 0 V E e.1 e.2 ∈ setOfEdge e.1 V E :=
    sigma_fan_in_setOfEdge hfan hsoe
  have hge1 : (sigmaFan 0 V E e.1 e.2, e.1) ∈ dart1OfFan V E := by
    have h := (properties_of_setOfEdge_fan 0 V E e.1
      (sigmaFan 0 V E e.1 e.2) hfan).mpr hs
    rwa [Set.pair_comm] at h
  have hfe : fFanPairExt 0 V E (sigmaFan 0 V E e.1 e.2, e.1)
      = fFanPair 0 V E (sigmaFan 0 V E e.1 e.2, e.1) := by
    simp only [fFanPairExt]
    exact ite_eq_left hge1
  have hinv : inverseSigmaFan 0 V E e.1 (sigmaFan 0 V E e.1 e.2) = e.2 := by
    have hcomp := (inverse_sigma_fan_comp hfan hsoe).1
    have hext : extensionSigmaFan 0 V E e.1 e.2 = sigmaFan 0 V E e.1 e.2 := by
      simp only [extensionSigmaFan, ite_eq_right (not_not.mpr hsoe)]
    rw [← hext]
    exact congrFun hcomp e.2
  change fFanPairExt 0 V E (sigmaFan 0 V E e.1 e.2, e.1) = e
  rw [hfe]
  change (e.1, inverseSigmaFan 0 V E e.1 (sigmaFan 0 V E e.1 e.2)) = e
  rw [hinv]

/-- HOL `fully_surrounded_tau_eq_taum`, non-`abs` form (`tauVEF_p2`). -/
theorem dart3_tauVEF_eq_taum {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) (hsub : V ⊆ ballAnnulus)
    {d : V3 × V3} (hd3 : d ∈ dartsK 3 (hypermapOfFanTl V E hfan)) :
    tauVEF_p2 V E ((hypermapOfFanTl V E hfan).face d) =
      taum (y1Fan d) (y2Fan d) (y3Fan V E d) (y4pFan V E d) (y5Fan V E d) (y6Fan d) := by
  rcases d with ⟨v, w⟩
  rw [y4p_eq_y4 hfan hd3]
  have hd1 : (v, w) ∈ dart1OfFan V E := dartsTl_mem hd3.1
  obtain ⟨hfeq, -, -, hwu, huv⟩ := fan3_cycle hfan hd1 hd3.2
  obtain ⟨-, hne12, hne13, hne23, ha1, ha2, ha3⟩ := dart3_three_azims' hfan hfs hd3
  have hfin : ((hypermapOfFanTl V E hfan).face (v, w)).Finite :=
    (hypermapOfFanTl V E hfan).face_finite _
  have htoF : hfin.toFinset = {(v, w), (w, sigmaFan 0 V E v w), (sigmaFan 0 V E v w, v)} := by
    ext x; rw [hfin.mem_toFinset, hfeq]; simp
  have hv1 := yk_norm_v hsub (yk_in_dart_inV hfan hd1).1
  have hv2 := yk_norm_v hsub (yk_in_dart_inV hfan hwu).1
  have hv3 := yk_norm_v hsub (yk_in_dart_inV hfan huv).1
  obtain ⟨h1, h2, h3, -, -, -⟩ := ys_eq hfan hd1
  unfold tauVEF_p2
  rw [setSum, dite_eq_left hfin, htoF, hd3.2, Finset.sum_insert (by simp [hne12, hne13]),
      Finset.sum_insert (by simp [hne23]), Finset.sum_singleton, ha1, ha2, ha3]
  unfold hDart_p2
  rw [← ly_eq_lmfun_clean hv1, ← ly_eq_lmfun_clean hv2, ← ly_eq_lmfun_clean hv3,
      ← h1, ← h2, ← h3]
  unfold taum solY lnazim
  rw [const1_eq_lpConst1]; unfold lpConst1
  have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
  push_cast; field_simp [hpi]; ring

/-! ## §1 HOL `dart4_azim2_eq_sum` (lp_ineqs_proofs:2079) -/

/-- HOL `dart4_azim2_eq_sum` (`lp_ineqs_proofs.vhl:2079`). -/
theorem dart4_azim2_eq_sum {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4) :
    azimDart V E (fFanPairExt 0 V E (v, w)) =
      dihY (y2Fan (v, w)) (y3Fan V E (v, w)) (y1Fan (v, w)) (y5Fan V E (v, w))
        (y6Fan (v, w)) (y4pFan V E (v, w)) +
      dihY (y2Fan (v, w)) (y7Fan V E (v, w)) (y3Fan V E (v, w)) (y8Fan V E (v, w))
        (y4pFan V E (v, w)) (y9Fan V E (v, w)) := by
  set u : V3 := inverse1SigmaFan 0 V E w v with hu_def
  set w' : V3 := inverse1SigmaFan 0 V E u w with hw'_def
  have hcyc := fan4_cycle hfan hd h4
  dsimp only at hcyc
  rw [← hu_def] at hcyc
  obtain ⟨-, hwu1, huw'1, hw'v1, hσvw0, hσw'v0, hx0, -, -, -⟩ := hcyc
  have hσvw : sigmaFan 0 V E v w = w' := by rw [hw'_def]; exact hσvw0
  have hσw'v : sigmaFan 0 V E w' v = u := hσw'v0
  have hdD : (v, w) ∈ dartOfFan V E := Or.inr hd
  have h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard := by omega
  have hsplit := fan_split_fan_face hfan hfs hdD
  have hFAN2 : FAN 0 V (splitFanEdge V E v w) := hsplit.1
  have hFS2 : FullySurrounded V (splitFanEdge V E v w) := hsplit.2.2
  have hn := n_split_fan_face hfan hfs hdD h3
  dsimp only at hn
  -- `d2 = (w, u)`
  have huinv : inverseSigmaFan 0 V E w v = u := by
    rw [← inverse_sigma_fan_eq_inverse1 (v := w) (w := v) hfan (by rw [Set.pair_comm]; exact hd)]
  have hd2u : fFanPair 0 V E (v, w) = (w, u) := by
    unfold fFanPair
    rw [huinv]
  -- `σ^{E2}` values
  have hσE2_w_w1 : sigmaFan 0 V (splitFanEdge V E v w) w (sigmaFan 0 V E v w) = v := by
    have h := congrArg Prod.snd hn.2.2.2.1
    simp only [nFanPair] at h
    exact h
  have hσE2_w1_w : sigmaFan 0 V (splitFanEdge V E v w) (sigmaFan 0 V E v w) w = u := by
    have h := congrArg Prod.snd hn.1
    simp only [nFanPair] at h
    have h' : sigmaFan 0 V E (sigmaFan 0 V E v w) v = u := by
      rw [hσvw]; exact hσw'v
    rw [h'] at h
    exact h
  have hσE2_w_u : sigmaFan 0 V (splitFanEdge V E v w) w u = sigmaFan 0 V E v w := by
    have h := congrArg Prod.snd hn.2.2.1
    simp only [nFanPair] at h
    rwa [hd2u] at h
  -- dart memberships in the split fan
  have hww1_E1 : (w, sigmaFan 0 V E v w) ∈ dart1OfFan V (splitFanEdge V E v w) := by
    change ({w, sigmaFan 0 V E v w} : Set V3) ∈ splitFanEdge V E v w
    unfold splitFanEdge
    exact Set.mem_insert _ _
  have hd2u_E1 : (w, u) ∈ dart1OfFan V (splitFanEdge V E v w) := by
    have h := fFanPair_mem_dart1 hfan hd
    rw [hd2u] at h
    exact dart1_subset_splitFanEdge v w h
  -- the two triangle `azimDart` values
  have hterm1 : azimDart V (splitFanEdge V E v w) (w, sigmaFan 0 V E v w) =
      dihY (y2Fan (v, w)) (y3Fan V E (v, w)) (y1Fan (v, w)) (y5Fan V E (v, w))
        (y6Fan (v, w)) (y4pFan V E (v, w)) := by
    rw [azimDart_eq_dihY_clean hFAN2 hFS2 hww1_E1]
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := ys_eq hFAN2 hww1_E1
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ys_eq hfan hd
    rw [g1, g2, g3, g4, g5, g6, k1, k2, k3, k4, k5, k6]
    rw [hσE2_w_w1, dist_comm (sigmaFan 0 V E v w) v, dist_comm w v]
  have hterm2 : azimDart V (splitFanEdge V E v w) (w, u) =
      dihY (y2Fan (v, w)) (y7Fan V E (v, w)) (y3Fan V E (v, w)) (y8Fan V E (v, w))
        (y4pFan V E (v, w)) (y9Fan V E (v, w)) := by
    rw [azimDart_eq_dihY_clean hFAN2 hFS2 hd2u_E1]
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := ys_eq hFAN2 hd2u_E1
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ys_eq hfan hd
    obtain ⟨hy8, hy7⟩ := y78_eq hfan hd h4
    obtain hy9 := y9_eq hfan hd h4
    dsimp only at hy8 hy7 hy9
    rw [← hu_def] at hy7
    rw [← hu_def, ← hw'_def] at hy8
    rw [← hσvw] at hy8
    rw [← hu_def] at hy9
    rw [g1, g2, g3, g4, g5, g6, k2, hy7, k3, hy8, k4, hy9]
    rw [hσE2_w_u, dist_comm u (sigmaFan 0 V E v w)]
  have haz := azim_split_fan_face_add hfan hfs hdD h3
  dsimp only at haz
  obtain ⟨haz1, -⟩ := haz
  have hfext : fFanPairExt 0 V E (v, w) = fFanPair 0 V E (v, w) := by
    simp only [fFanPairExt]
    exact ite_eq_left hd
  rw [hfext, haz1, hd2u, hterm1, hterm2]

/-! ## §2 HOL `dart4_azim_cross_split` (lp_ineqs_proofs:2158) -/

/-- HOL `dart4_azim_cross_split` (`lp_ineqs_proofs.vhl:2158`). -/
theorem dart4_azim_cross_split {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4) :
    azimDart V E (v, w) =
      dihY (y1Fan (v, w)) (y3Fan V E (v, w)) (y7Fan V E (v, w)) (y8Fan V E (v, w))
        (y4pFan V E (fFanPairExt 0 V E (v, w))) (y5Fan V E (v, w)) +
      dihY (y1Fan (v, w)) (y2Fan (v, w)) (y7Fan V E (v, w)) (y9Fan V E (v, w))
        (y4pFan V E (fFanPairExt 0 V E (v, w))) (y6Fan (v, w)) := by
  set u : V3 := inverse1SigmaFan 0 V E w v with hu_def
  set w' : V3 := inverse1SigmaFan 0 V E u w with hw'_def
  have hcyc := fan4_cycle hfan hd h4
  dsimp only at hcyc
  rw [← hu_def] at hcyc
  obtain ⟨hfeq, -, -, hw'v1, hσvw0, hσw'v0, -, -, -, -⟩ := hcyc
  have hσvw : sigmaFan 0 V E v w = w' := by rw [hw'_def]; exact hσvw0
  -- `inv f d = (w', v)`, `f (inv f d) = d`, and the face card of `inv f d`
  have hinv : Function.invFun (fFanPairExt 0 V E) (v, w) = (w', v) := by
    rw [yk_invFunFFanPairExt_apply hfan (v, w), ite_eq_left hd, hσvw]
  have hw'vF : (w', v) ∈ (hypermapOfFanTl V E hfan).face (v, w) := by
    rw [hfeq]
    exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr
      (Or.inr (Set.mem_insert_iff.mpr (Or.inr rfl)))))
  have h4' : ((hypermapOfFanTl V E hfan).face (w', v)).ncard = 4 := by
    rw [(Hypermap.face_eq_of_mem (hypermapOfFanTl V E hfan) hw'vF).symm]
    exact h4
  have hsum := dart4_azim2_eq_sum hfan hfs hw'v1 h4'
  -- rewrite `f (inv f d) = d` and the `y`-dictionary of `inv f d`
  have hcancel : fFanPairExt 0 V E (w', v) = (v, w) := by
    rw [← hσvw]
    exact fFanPairExt_apply_invFun hfan hd
  rw [hcancel] at hsum
  rw [← hinv] at hsum
  obtain ⟨k1, k2, k3, k5, k6, k7, k8, k9⟩ := dart4_y_invf_eq hfan hd h4
  rw [k1, k2, k3, k5, k6, k7, k8, k9] at hsum
  rw [← dart4_cross_eq_y4' hfan hd h4] at hsum
  rw [dihY_swap23_p19 (y1Fan (v, w)) (y7Fan V E (v, w)) (y3Fan V E (v, w))
    (y8Fan V E (v, w)) (y5Fan V E (v, w))
    (y4pFan V E (fFanPairExt 0 V E (v, w)))] at hsum
  exact hsum

/-! ## §3 HOL `dart4_tauVEF_eq_tauq` (lp_ineqs_proofs:1905) -/

/-- HOL `dart4_tauVEF_eq_tauq` (`lp_ineqs_proofs.vhl:1905`). -/
theorem dart4_tauVEF_eq_tauq {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) (hsub : V ⊆ ballAnnulus)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face d).ncard = 4) :
    tauVEF_p2 V E ((hypermapOfFanTl V E hfan).face d) =
      tauq (y1Fan d) (y2Fan d) (y3Fan V E d) (y4pFan V E d)
        (y5Fan V E d) (y6Fan d) (y7Fan V E d) (y8Fan V E d) (y9Fan V E d) := by
  obtain ⟨v, w⟩ := d
  set u : V3 := inverse1SigmaFan 0 V E w v with hu_def
  set w' : V3 := inverse1SigmaFan 0 V E u w with hw'_def
  have hcyc := fan4_cycle hfan hd h4
  dsimp only at hcyc
  rw [← hu_def] at hcyc
  obtain ⟨-, -, -, hw'v1, hσvw0, hσw'v0, -, -, -, -⟩ := hcyc
  have hσvw : sigmaFan 0 V E v w = w' := by rw [hw'_def]; exact hσvw0
  have hσw'v : sigmaFan 0 V E w' v = u := hσw'v0
  have hdD : (v, w) ∈ dartOfFan V E := Or.inr hd
  have h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard := by omega
  have hsplit := fan_split_fan_face hfan hfs hdD
  have hFAN2 : FAN 0 V (splitFanEdge V E v w) := hsplit.1
  have hFS2 : FullySurrounded V (splitFanEdge V E v w) := hsplit.2.2
  have hface := face_split_fan_face_explicit hfan hfs hdD hFAN2 h3
  dsimp only at hface
  obtain ⟨-, -, hcard_a, hcard_b, -, -, -, -, -, -⟩ := hface
  have htau := tau_split_fan_face_add hfan hfs hdD hFAN2 h3
  dsimp only at htau
  -- `n_split` sigma values
  have hn := n_split_fan_face hfan hfs hdD h3
  dsimp only at hn
  have huinv : inverseSigmaFan 0 V E w v = u := by
    rw [← inverse_sigma_fan_eq_inverse1 (v := w) (w := v) hfan (by rw [Set.pair_comm]; exact hd)]
  have hd2u : fFanPair 0 V E (v, w) = (w, u) := by
    unfold fFanPair
    rw [huinv]
  have hσE2_w_w1 : sigmaFan 0 V (splitFanEdge V E v w) w (sigmaFan 0 V E v w) = v := by
    have h := congrArg Prod.snd hn.2.2.2.1
    simp only [nFanPair] at h
    exact h
  have hσE2_w1_w : sigmaFan 0 V (splitFanEdge V E v w) (sigmaFan 0 V E v w) w = u := by
    have h := congrArg Prod.snd hn.1
    simp only [nFanPair] at h
    have h' : sigmaFan 0 V E (sigmaFan 0 V E v w) v = u := by
      rw [hσvw]; exact hσw'v
    rw [h'] at h
    exact h
  have hσE2_w_u : sigmaFan 0 V (splitFanEdge V E v w) w u = sigmaFan 0 V E v w := by
    have h := congrArg Prod.snd hn.2.2.1
    simp only [nFanPair] at h
    rwa [hd2u] at h
  have hvw_ne : v ≠ w := edge_ne_of_fan hfan hd
  have hv_ne_w1 : v ≠ sigmaFan 0 V E v w := by
    rw [hσvw]
    exact (edge_ne_of_fan hfan hw'v1).symm
  have hσE2_v_w : sigmaFan 0 V (splitFanEdge V E v w) v w = sigmaFan 0 V E v w := by
    have hgen := hn.2.2.2.2 (v, w) (Or.inr (dart1_subset_splitFanEdge v w hd))
      (fun h => hv_ne_w1 (congrArg Prod.fst h))
      (fun h => hv_ne_w1 (congrArg Prod.fst h))
      (fun h => hvw_ne (congrArg Prod.fst h))
      (fun h => hvw_ne (congrArg Prod.fst h))
    have h := congrArg Prod.snd hgen
    simpa only [nFanPair] using h
  -- dart memberships in the split fan
  have hvw1 : (v, w) ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w hd
  have hw1w1 : (sigmaFan 0 V E v w, w) ∈ dart1OfFan V (splitFanEdge V E v w) := by
    change ({sigmaFan 0 V E v w, w} : Set V3) ∈ splitFanEdge V E v w
    rw [Set.pair_comm]
    unfold splitFanEdge
    exact Set.mem_insert _ _
  -- triangle 1: `(v,w)`
  have hta : tauVEF_p2 V (splitFanEdge V E v w)
      ((hypermapOfFanTl V (splitFanEdge V E v w) hFAN2).face (v, w)) =
      taum (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w)) (y4pFan V E (v, w))
        (y5Fan V E (v, w)) (y6Fan (v, w)) := by
    have h3a : (v, w) ∈ dartsK 3 (hypermapOfFanTl V (splitFanEdge V E v w) hFAN2) :=
      ⟨mem_dartsTl hvw1, hcard_a⟩
    rw [dart3_tauVEF_eq_taum hFAN2 hFS2 hsub h3a]
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := ys_eq hFAN2 hvw1
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ys_eq hfan hd
    rw [g1, g2, g3, g4, g5, g6, k3, k4, k5, hσE2_v_w]
  -- triangle 2: `(σ_v w, w)`
  have htb : tauVEF_p2 V (splitFanEdge V E v w)
      ((hypermapOfFanTl V (splitFanEdge V E v w) hFAN2).face
        (sigmaFan 0 V E v w, w)) =
      taum (y3Fan V E (v, w)) (y2Fan (v, w)) (y7Fan V E (v, w)) (y9Fan V E (v, w))
        (y8Fan V E (v, w)) (y4pFan V E (v, w)) := by
    have h3b : (sigmaFan 0 V E v w, w) ∈
        dartsK 3 (hypermapOfFanTl V (splitFanEdge V E v w) hFAN2) :=
      ⟨mem_dartsTl hw1w1, by rw [hcard_b]; omega⟩
    rw [dart3_tauVEF_eq_taum hFAN2 hFS2 hsub h3b]
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := ys_eq hFAN2 hw1w1
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ys_eq hfan hd
    obtain ⟨hy8, hy7⟩ := y78_eq hfan hd h4
    obtain hy9 := y9_eq hfan hd h4
    dsimp only at hy8 hy7 hy9
    rw [← hu_def] at hy7
    rw [← hu_def, ← hw'_def] at hy8
    rw [← hσvw] at hy8
    rw [← hu_def] at hy9
    rw [g1, g2, g3, g4, g5, g6, k3, k2, hy7, hy9, hy8, k4]
    rw [hσE2_w1_w, dist_comm (sigmaFan 0 V E v w) w]
  rw [htau, hta, htb]
  unfold tauq taum solY lnazim
  rw [dihY_swap23_p19 (y3Fan V E (v, w)) (y2Fan (v, w)) (y7Fan V E (v, w))
        (y9Fan V E (v, w)) (y8Fan V E (v, w)) (y4pFan V E (v, w)),
      dihY_swap23_p19 (y2Fan (v, w)) (y7Fan V E (v, w)) (y3Fan V E (v, w))
        (y8Fan V E (v, w)) (y4pFan V E (v, w)) (y9Fan V E (v, w)),
      dihY_swap23_p19 (y7Fan V E (v, w)) (y3Fan V E (v, w)) (y2Fan (v, w))
        (y4pFan V E (v, w)) (y9Fan V E (v, w)) (y8Fan V E (v, w))]
  ring

/-! ## §4 Unconditional `tauq_cross_split` and `ineq119TauVEF` -/

/-- HOL `tauq_cross_split` (`lp_ineqs_proofs.vhl:2132`), unconditional. -/
theorem tauq_cross_split {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) (hsub : V ⊆ ballAnnulus)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4) :
    tauq (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w)) (y4pFan V E (v, w))
        (y5Fan V E (v, w)) (y6Fan (v, w)) (y7Fan V E (v, w)) (y8Fan V E (v, w))
        (y9Fan V E (v, w))
      = taum (y1Fan (v, w)) (y3Fan V E (v, w)) (y7Fan V E (v, w))
          (y8Fan V E (v, w)) (y4pFan V E (fFanPairExt 0 V E (v, w))) (y5Fan V E (v, w))
        + taum (y1Fan (v, w)) (y2Fan (v, w)) (y7Fan V E (v, w))
          (y9Fan V E (v, w)) (y4pFan V E (fFanPairExt 0 V E (v, w))) (y6Fan (v, w)) := by
  have hfd : fFanPairExt 0 V E (v, w) ∈ dart1OfFan V E := yk_fd_in hfan hd
  have hface_eq : (hypermapOfFanTl V E hfan).face (fFanPairExt 0 V E (v, w)) =
      (hypermapOfFanTl V E hfan).face (v, w) := by
    have hmem1 : fFanPairExt 0 V E (v, w) ∈
        orbitMap (hypermapOfFanTl V E hfan).faceMap (v, w) := by
      refine ⟨1, ?_⟩
      rw [pow_one, faceMapTl_apply hd]
      simp only [fFanPairExt, ite_eq_left hd]
    exact orbitMap_eq_of_mem (hypermapOfFanTl V E hfan).faceMap_permutes hmem1
  have h4f : ((hypermapOfFanTl V E hfan).face (fFanPairExt 0 V E (v, w))).ncard = 4 := by
    rw [hface_eq]; exact h4
  have htauq_f : tauVEF_p2 V E ((hypermapOfFanTl V E hfan).face (v, w)) =
      tauq (y1Fan (fFanPairExt 0 V E (v, w))) (y2Fan (fFanPairExt 0 V E (v, w)))
        (y3Fan V E (fFanPairExt 0 V E (v, w))) (y4pFan V E (fFanPairExt 0 V E (v, w)))
        (y5Fan V E (fFanPairExt 0 V E (v, w))) (y6Fan (fFanPairExt 0 V E (v, w)))
        (y7Fan V E (fFanPairExt 0 V E (v, w))) (y8Fan V E (fFanPairExt 0 V E (v, w)))
        (y9Fan V E (fFanPairExt 0 V E (v, w))) := by
    rw [← hface_eq]
    exact dart4_tauVEF_eq_tauq hfan hfs hsub hfd h4f
  exact tauqCrossSplitOf hfan hd h4
    (dart4_tauVEF_eq_tauq hfan hfs hsub hd h4)
    htauq_f

/-- HOL `ineq119_tauVEF` with the D1 debt discharged. -/
theorem ineq119TauVEF_uncond {V : Set V3} (hlpfan : LpFan V (ESTD V))
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : Kepler.Text.lp_main_estimate)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V (ESTD V))
    (h4 : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v, w)).ncard = 4)
    (hb5 : y5Fan V (ESTD V) (v, w) ≤ 2.52) (hb6 : y6Fan (v, w) ≤ 2.52)
    (hb8 : y8Fan V (ESTD V) (v, w) ≤ 2.52) (hb9 : y9Fan V (ESTD V) (v, w) ≤ 2.52) :
    tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v, w))
      - 0.453 * azimDart V (ESTD V) (v, w) + 0.777 ≥ 0 := by
  have hfd : fFanPairExt 0 V (ESTD V) (v, w) ∈ dart1OfFan V (ESTD V) :=
    yk_fd_in hlpfan.1 hd
  have hface_eq : (hypermapOfFanTl V (ESTD V) hlpfan.1).face
        (fFanPairExt 0 V (ESTD V) (v, w)) =
      (hypermapOfFanTl V (ESTD V) hlpfan.1).face (v, w) := by
    have hmem1 : fFanPairExt 0 V (ESTD V) (v, w) ∈
        orbitMap (hypermapOfFanTl V (ESTD V) hlpfan.1).faceMap (v, w) := by
      refine ⟨1, ?_⟩
      rw [pow_one, faceMapTl_apply hd]
      simp only [fFanPairExt, ite_eq_left hd]
    exact orbitMap_eq_of_mem
      (hypermapOfFanTl V (ESTD V) hlpfan.1).faceMap_permutes hmem1
  have h4f : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face
      (fFanPairExt 0 V (ESTD V) (v, w))).ncard = 4 := by
    rw [hface_eq]; exact h4
  have htauq_f : tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v, w)) =
      tauq (y1Fan (fFanPairExt 0 V (ESTD V) (v, w)))
        (y2Fan (fFanPairExt 0 V (ESTD V) (v, w)))
        (y3Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
        (y4pFan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
        (y5Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
        (y6Fan (fFanPairExt 0 V (ESTD V) (v, w)))
        (y7Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
        (y8Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
        (y9Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w))) := by
    rw [← hface_eq]
    exact dart4_tauVEF_eq_tauq hlpfan.1 hlpfan.2.1 hlpfan.2.2.2.1 hfd h4f
  exact ineq119TauVEF hlpfan hlpineq hmain hd h4 hb5 hb6 hb8 hb9
    (dart4_tauVEF_eq_tauq hlpfan.1 hlpfan.2.1 hlpfan.2.2.2.1 hd h4)
    htauq_f
    (dart4_azim_cross_split hlpfan.1 hlpfan.2.1 hd h4)


end Kepler.Text.LP.GeoCore.SplitFan
end
