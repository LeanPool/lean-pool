/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Graphs.StaticPeel.Tight.VertexStarLP
public import LeanPool.Kepler.Graphs.StaticPeel.TameFgraphBridge
public import LeanPool.Kepler.Graphs.StaticCert.SoundS7AzimTau

/-!
# Geometric witness for graph azimuth and squander bounds

A contravening fan with the linear-program estimates supplies an `AzimTauWitness` for an
isomorphic tame graph. The pullback identifies corresponding darts and translates the
geometric angle, length, and squander estimates to the graph's face list.
-/

@[expose] public section


attribute [-instance] Kepler.Text.dartDecEq2 Kepler.Text.dartDecEq3

namespace Kepler.Text.Tame.Tight

open Kepler.Geom Kepler.Text Kepler.Text.Fan
open Kepler.Text.TameLp hiding ESTD Contravening
open Kepler.Assembly (ESTD Contravening LpIneqs idsLpIneqs lpIneqProp GoodList listPairs
  listOfDarts)
open Kepler.Graphs (fgraph)
open Kepler.Graphs.StaticCert (AzimTauWitness admissibleS7F squanderTarget vertsF)
open Kepler.Text.Tame.Static (HL AllUniq GoodListNodesStatic StaticTamePlanarHypermap
  AdmissibleS7Hypermap mem_darts_HL_iff edgeMap_HL nodeMap_HL faceMap_HL
  face_HL_eq_listPairs node_HL_eq_fiber listPairs_length listPairs_getElem
  listPairs_set_ncard rxMemListDarts iso_orbit_image tameTightS7_fgraph_of_hypermap_s7_with_w)
open Kepler.Text.LP.GeoCore.Point (lprhazimFan lprhoFan lplnFan lpynFan lptauFan lpConst1
  azimDart_nonneg)
open Kepler.Text.LP.GeoCore.HeadSupply (lprhoFan_eq_exact lplnFan_eq_linear lprhoFan_bounds)
open Kepler.Text.LP.GeoCore.RealConst (pi_bounds_d20 sol0_bounds_d18 piLoQ piHiQ sol0LoQ sol0HiQ)
open Kepler.Text.LP.GeoCore.YBridge (azimDart_eq_dihY_clean rhazimFan_eq_rhazim_clean
  dart3_tauFan_eq_taum)
open Kepler.Text.LP.GeoCore.Ineq106 (deltaY_pos_of_Icc_252 y4pFan_ge_252_of_card_gt_3)

private theorem az_two_mul_h0_eq : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num

private theorem az_two_eq_two0 : (2.0 : ℝ) = 2 := by norm_num

private theorem az_up02 {y : ℝ} (h : (2 : ℝ) ≤ y ∧ y ≤ 2.52) : (2.0 : ℝ) ≤ y ∧ y ≤ (2.52 : ℝ) :=
  ⟨az_two_eq_two0 ▸ h.1, h.2⟩

private theorem az_ybox6 {V : Set V3} (hlpfan : LpFan V (ESTD V)) {y : V3 × V3}
    (hy1 : y ∈ dart1OfFan V (ESTD V)) :
    ((2 : ℝ) ≤ y1Fan y ∧ y1Fan y ≤ 2.52) ∧
    ((2 : ℝ) ≤ y2Fan y ∧ y2Fan y ≤ 2.52) ∧
    ((2 : ℝ) ≤ y3Fan V (ESTD V) y ∧ y3Fan V (ESTD V) y ≤ 2.52) ∧
    ((2 : ℝ) ≤ y4Fan V (ESTD V) y ∧ y4Fan V (ESTD V) y ≤ 2.52) ∧
    ((2 : ℝ) ≤ y5Fan V (ESTD V) y ∧ y5Fan V (ESTD V) y ≤ 2.52) ∧
    ((2 : ℝ) ≤ y6Fan y ∧ y6Fan y ≤ 2.52) := by
  have hfan := hlpfan.1; have hsub := hlpfan.2.2.2.1; have hpack := hlpfan.2.2.2.2
  exact ⟨⟨by linarith [y1_lo hfan hsub hy1], by linarith [y1_hi hfan hsub hy1, az_two_mul_h0_eq]⟩,
    ⟨by linarith [y2_lo hfan hsub hy1], by linarith [y2_hi hfan hsub hy1, az_two_mul_h0_eq]⟩,
    ⟨by linarith [y3_lo hfan hsub hy1], by linarith [y3_hi hfan hsub hy1, az_two_mul_h0_eq]⟩,
    ⟨by linarith [y4_lo hfan hpack hy1], by linarith [y4_hi_std2 hfan rfl hy1, az_two_mul_h0_eq]⟩,
    ⟨by linarith [y5_lo hfan hpack hy1], by linarith [y5_hi_std2 hfan rfl hy1, az_two_mul_h0_eq]⟩,
    ⟨by linarith [y6_lo hfan hpack hy1], by linarith [y6_hi_std2 rfl hy1, az_two_mul_h0_eq]⟩⟩

private theorem az_dart3_tau_eq_taum {V : Set V3} (hlpfan : LpFan V (ESTD V))
    (hmain : lp_main_estimate) {y : V3 × V3} (hy3 : y ∈ dartsK 3 (hypermapOfFanTl V (ESTD V)
      hlpfan.1)) :
    tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face y) =
      taum (y1Fan y) (y2Fan y) (y3Fan V (ESTD V) y) (y4Fan V (ESTD V) y)
        (y5Fan V (ESTD V) y) (y6Fan y) := by
  have hnn := ineq_tau3_tauVEF_std V hlpfan hmain.2.1 y hy3
  have h1 := dart3_tauFan_eq_taum hlpfan.1 hlpfan.2.1 hlpfan.2.2.2.1 hy3 hnn
  have h2 : tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face y) =
      lptauFan V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face y) := by
    unfold lptauFan
    exact (abs_of_nonneg hnn).symm
  rw [h2]; exact h1

private theorem az_per_dart_ineq106 {V : Set V3} (hlpfan : LpFan V (ESTD V))
    (hlpineq : LpIneqs) {y : V3 × V3} (hy1 : y ∈ dart1OfFan V (ESTD V))
    (hgt : 3 < ((hypermapOfFanTl V (ESTD V) hlpfan.1).face y).ncard) :
    (4.215 : ℝ) ≤ azimDart V (ESTD V) y +
      0.402 * (y2Fan y + y3Fan V (ESTD V) y + y5Fan V (ESTD V) y + y6Fan y) - 0.315 * y1Fan y := by
  obtain ⟨b1, b2, b3, _, b5, b6⟩ := az_ybox6 hlpfan hy1
  have hy4p := y4pFan_ge_252_of_card_gt_3 hlpfan hy1 hgt
  have hst : Kepler.Assembly.lpIneqStatement_079 := hlpineq "3020140039" (by decide)
  have h79 := hst _ _ _ 2.52 _ _ (az_up02 b1) (az_up02 b2) (az_up02 b3)
    ⟨le_refl _, le_refl _⟩ (az_up02 b5) (az_up02 b6)
  have hd_pos := deltaY_pos_of_Icc_252 b1 b2 b3 b5 b6
  have hd_nn : 0 ≤ deltaY (y1Fan y) (y2Fan y) (y3Fan V (ESTD V) y)
      (y4pFan V (ESTD V) y) (y5Fan V (ESTD V) y) (y6Fan y) := by
    rcases y with ⟨v, w⟩
    have h4 := DELTA_Y_POS_4POINTS (0 : V3) v w (sigmaFan 0 V (ESTD V) v w)
    have hy := ys_eq_alt hlpfan.1 hy1
    simpa [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2, dist_zero_left,
      dist_comm] using h4
  have hmono := dih_y_mono_p22 _ _ _ 2.52 _ _ _ hy4p (by linarith [b1.1]) (by norm_num) hd_pos hd_nn
  have hle_dih : dihY (y1Fan y) (y2Fan y) (y3Fan V (ESTD V) y) 2.52 (y5Fan V (ESTD V) y) (y6Fan y) ≤
      dihY (y1Fan y) (y2Fan y) (y3Fan V (ESTD V) y) (y4pFan V (ESTD V) y) (y5Fan V (ESTD V) y)
        (y6Fan y) := hmono
  have haz := azimDart_eq_dihY_clean hlpfan.1 hlpfan.2.1 hy1
  rw [haz]; norm_num at h79 ⊢; linarith [h79, hle_dih]

private theorem az_pow_nodeMap_fst_eq {V : Set V3} {hfan : FAN 0 V (ESTD V)}
    {x : V3 × V3} (hx : x ∈ (kcH V hfan).darts) :
    ∀ n : ℕ, (((kcH V hfan).nodeMap ^ n) x).1 = x.1 ∧
      ((kcH V hfan).nodeMap ^ n) x ∈ dart1OfFan V (ESTD V) := by
  intro n; induction n with
  | zero => exact ⟨rfl, dartsTl_mem hx⟩
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change ((hypermapOfFanTl V (ESTD V) hfan).nodeMap (((kcH V hfan).nodeMap ^ n) x)).1 = x.1 ∧
      (hypermapOfFanTl V (ESTD V) hfan).nodeMap (((kcH V hfan).nodeMap ^ n) x) ∈ dart1OfFan V (ESTD
        V)
    rw [nodeMapTl_apply ih.2]
    exact ⟨ih.1, Kepler.Text.LP.GeoCore.YBridge.sigmaFan_mem_dart1_clean hfan ih.2⟩

private theorem az_mem_vertsF_iff {L : fgraph ℕ} {v : ℕ} :
    v ∈ vertsF L ↔ ∃ F ∈ L, v ∈ F := by
  unfold vertsF; rw [List.mem_eraseDups, List.mem_flatten]

private theorem az_listPairs_fst_mem {F : List ℕ} {v : ℕ} (hv : v ∈ F) :
    ∃ d ∈ listPairs F, d.1 = v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have hpos : 0 < F.length := by omega
  refine ⟨(listPairs F)[i]'(by rw [listPairs_length]; exact hi), List.getElem_mem _, ?_⟩
  rw [listPairs_getElem hi]

private theorem faceListPairsNeNil {L : fgraph ℕ} (hL : GoodList L)
    {F : List ℕ} (hF : F ∈ L) : listPairs F ≠ [] := by
  apply List.length_pos_iff_ne_nil.mp
  rw [listPairs_length]
  exact List.length_pos_iff_ne_nil.mpr (hL.2.1 F hF)

private theorem az_nfloor_le (a : ℕ) (b : ℝ) (hnn : 0 ≤ (a : ℝ) * b) : ((nfloor a b : ℕ) : ℝ) ≤ (a :
  ℝ) * b := by
  unfold nfloor
  have h := Nat.floor_le (show 0 ≤ b * (a : ℝ) by linarith)
  linarith

private abbrev FaceDartTransport (L : fgraph ℕ) [DecidableEq (V3 × V3)]
    (H : Hypermap (V3 × V3))
    (f : V3 × V3 → ℕ × ℕ) (vMap : ℕ → V3) (dInv : ℕ × ℕ → V3 × V3) : Prop :=
  ∀ {F : List ℕ}, F ∈ L → ∀ {d : ℕ × ℕ}, d ∈ listPairs F →
    dInv d ∈ H.darts ∧ f (dInv d) = d ∧
    vMap d.1 = (dInv d).1 ∧ vMap d.2 = (dInv d).2 ∧
    (H.face (dInv d)).ncard = F.length

private abbrev FaceSquanderTransport (V : Set V3) (L : fgraph ℕ) [DecidableEq (V3 × V3)]
    (H : Hypermap (V3 × V3)) (dInv : ℕ × ℕ → V3 × V3) (τFn : List ℕ → ℝ) : Prop :=
  ∀ {F : List ℕ}, F ∈ L → ∀ {d : ℕ × ℕ}, d ∈ listPairs F →
    τFn F = tauVEF_p2 V (ESTD V) (H.face (dInv d))

private abbrev FaceNodePredecessor (L : fgraph ℕ) (hL : GoodList L) : Prop :=
  ∀ {F : List ℕ}, F ∈ L → ∀ {j : ℕ} (hj : j < F.length),
    let v := F[j]'hj
    let vn := F[(j + 1) % F.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj))
    let vp := F[(j + F.length - 1) % F.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj))
    (HL L hL).nodeMap (v, vn) = (v, vp)

private abbrev TriangleDartLengths (V : Set V3) (L : fgraph ℕ) [DecidableEq (V3 × V3)]
    (H : Hypermap (V3 × V3)) (dInv : ℕ × ℕ → V3 × V3)
    (yFn : ℕ → ℝ) (eFn : ℕ × ℕ → ℝ) : Prop :=
  ∀ {F : List ℕ}, F ∈ L → F.length = 3 → ∀ {j : ℕ} (hj : j < F.length),
    let v := F[j]'hj
    let vn := F[(j + 1) % F.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj))
    let vp := F[(j + F.length - 1) % F.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj))
    let x := dInv (v, vn)
    x ∈ H.darts ∧ (H.face x).ncard = 3 ∧
    y1Fan x = yFn v ∧ y2Fan x = yFn vn ∧ y3Fan V (ESTD V) x = yFn vp ∧
    y6Fan x = eFn (v, vn) ∧ y5Fan V (ESTD V) x = eFn (v, vp)

private noncomputable def pulledBackVertex
    (H : @Hypermap (V3 × V3) Kepler.Text.dartDecEq3)
    (f : V3 × V3 → ℕ × ℕ) (u : ℕ) : V3 := by
  classical
  exact if h : ∃ x ∈ H.darts, (f x).1 = u then h.choose.1 else 0

private noncomputable def pulledBackDart
    (H : @Hypermap (V3 × V3) Kepler.Text.dartDecEq3)
    (f : V3 × V3 → ℕ × ℕ) (d : ℕ × ℕ) : V3 × V3 := by
  classical
  exact if h : ∃ x ∈ H.darts, f x = d then h.choose else (0, 0)

private noncomputable def pulledBackSquander (V : Set V3)
    (H : @Hypermap (V3 × V3) Kepler.Text.dartDecEq3)
    (dInv : ℕ × ℕ → V3 × V3) (F : List ℕ) : ℝ := by
  classical
  exact if h : ∃ d ∈ listPairs F, True then
    tauVEF_p2 V (ESTD V) (H.face (dInv h.choose))
  else 0

private theorem pullbackFirstVertex :
    letI : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
    ∀ (V : Set V3),
    ∀ (hfan : FAN 0 V (ESTD V)),
    ∀ (L : fgraph ℕ),
    ∀ (hL : GoodList L),
    GoodListNodesStatic L hL →
    let H : Hypermap (V3 × V3) := kcH V hfan
    ∀ (f : V3 × V3 → ℕ × ℕ),
    Set.BijOn f H.darts (HL L hL).darts →
    (∀ x ∈ H.darts, (HL L hL).nodeMap (f x) = f (H.nodeMap x)) →
    let vMap : ℕ → V3 := pulledBackVertex H f
    ∀ x ∈ H.darts, vMap (f x).1 = x.1 := by
  classical
  let : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
  intro V hfan L hL hGN H f hbij hn vMap x hx
  have hex : ∃ y ∈ H.darts, (f y).1 = (f x).1 := ⟨x, hx, rfl⟩
  change (if h : ∃ y ∈ H.darts, (f y).1 = (f x).1 then h.choose.1 else 0) = x.1
  rw [dite_eq_left hex]
  obtain ⟨hy, hfy1⟩ := hex.choose_spec
  have hfxL : f x ∈ listOfDarts L := (mem_darts_HL_iff hL).mp (hbij.1 hx)
  have hfyL : f hex.choose ∈ listOfDarts L := (mem_darts_HL_iff hL).mp (hbij.1 hy)
  have hmemN : f hex.choose ∈ (HL L hL).node (f x) := by
    rw [node_HL_eq_fiber hL hGN hfxL]; exact ⟨hfyL, hfy1⟩
  have himg : (HL L hL).node (f x) = f '' H.node x := iso_orbit_image H.nodeMap_permutes hn hx
  rw [himg] at hmemN
  obtain ⟨z, hz, hfz⟩ := hmemN
  have hz_eq : z = hex.choose := hbij.2.1 (H.node_subset_darts hx hz) hy hfz
  obtain ⟨k, hk⟩ := hz
  have hfst := (az_pow_nodeMap_fst_eq hx k).1
  rw [← hz_eq, ← hk]; exact hfst

private theorem pullbackSecondVertex :
    letI : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
    ∀ (V : Set V3),
    ∀ (hfan : FAN 0 V (ESTD V)),
    ∀ (L : fgraph ℕ),
    ∀ (hL : GoodList L),
    let H : Hypermap (V3 × V3) := kcH V hfan
    ∀ (f : V3 × V3 → ℕ × ℕ),
    Set.BijOn f H.darts (HL L hL).darts →
    (∀ x ∈ H.darts, (HL L hL).edgeMap (f x) = f (H.edgeMap x)) →
    let vMap : ℕ → V3 := pulledBackVertex H f
    (∀ x ∈ H.darts, vMap (f x).1 = x.1) →
    ∀ x ∈ H.darts, vMap (f x).2 = x.2 := by
  classical
  let : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
  intro V hfan L hL H f hbij he vMap hvMap_fst x hx
  have hxe : H.edgeMap x ∈ H.darts := H.edgeMap_permutes.apply_mem hx
  have hfxL : f x ∈ listOfDarts L := (mem_darts_HL_iff hL).mp (hbij.1 hx)
  have hfxe : f (H.edgeMap x) = ((f x).2, (f x).1) := by
    rw [← he x hx, edgeMap_HL hL hfxL]
  have h1 := hvMap_fst (H.edgeMap x) hxe
  rw [hfxe] at h1
  have he_val : H.edgeMap x = (x.2, x.1) := by
    have hx1 : x ∈ dart1OfFan V (ESTD V) := dartsTl_mem hx
    exact edgeMapTl_apply hx1
  rw [he_val] at h1; exact h1

private theorem pullbackDartInverse :
    letI : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
    ∀ (V : Set V3),
    ∀ (hfan : FAN 0 V (ESTD V)),
    ∀ (L : fgraph ℕ),
    ∀ (hL : GoodList L),
    let H : Hypermap (V3 × V3) := kcH V hfan
    ∀ (f : V3 × V3 → ℕ × ℕ),
    Set.BijOn f H.darts (HL L hL).darts →
    let dInv : ℕ × ℕ → V3 × V3 := pulledBackDart H f
    ∀ x ∈ H.darts, dInv (f x) = x := by
  classical
  let : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
  intro V hfan L hL H f hbij dInv x hx
  have hex : ∃ y ∈ H.darts, f y = f x := ⟨x, hx, rfl⟩
  change (if h : ∃ y ∈ H.darts, f y = f x then h.choose else (0, 0)) = x
  rw [dite_eq_left hex]
  exact hbij.2.1 hex.choose_spec.1 hx hex.choose_spec.2

private theorem transportFaceDart :
    letI : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
    ∀ (V : Set V3),
    ∀ (hfan : FAN 0 V (ESTD V)),
    ∀ (L : fgraph ℕ),
    ∀ (hL : GoodList L),
    AllUniq L →
    let H : Hypermap (V3 × V3) := kcH V hfan
    ∀ (f : V3 × V3 → ℕ × ℕ),
    Set.BijOn f H.darts (HL L hL).darts →
    (∀ x ∈ H.darts, (HL L hL).faceMap (f x) = f (H.faceMap x)) →
    let vMap : ℕ → V3 := pulledBackVertex H f
    (∀ x ∈ H.darts, vMap (f x).1 = x.1) →
    (∀ x ∈ H.darts, vMap (f x).2 = x.2) →
    let dInv : ℕ × ℕ → V3 × V3 := pulledBackDart H f
    (∀ x ∈ H.darts, dInv (f x) = x) →
    FaceDartTransport L H f vMap dInv := by
  classical
  let : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
  intro V hfan L hL hUniq H f hbij hf vMap hvMap_fst hvMap_snd dInv hdInv_spec F hFL d hdF
  have hdL : d ∈ listOfDarts L := rxMemListDarts.mpr ⟨F, hFL, hdF⟩
  obtain ⟨x, hx, hfx⟩ := hbij.2.2 ((mem_darts_HL_iff hL).mpr hdL)
  have hinv : dInv d = x := by rw [← hfx]; exact hdInv_spec x hx
  rw [hinv]
  have hfl := face_HL_eq_listPairs hL hFL (hUniq F hFL) hdF
  have hfi : (HL L hL).face (f x) = f '' H.face x := iso_orbit_image H.faceMap_permutes hf hx
  have hfc : (H.face x).ncard = F.length := by
    rw [← (hbij.2.1.mono (H.face_subset_darts hx)).ncard_image, ← hfi, hfx, hfl,
      listPairs_set_ncard hL hFL]
  exact ⟨hx, hfx, by rw [← hfx]; exact hvMap_fst x hx, by rw [← hfx]; exact hvMap_snd x hx, hfc⟩

private theorem transportFaceSquander :
    letI : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
    ∀ (V : Set V3),
    ∀ (hfan : FAN 0 V (ESTD V)),
    ∀ (L : fgraph ℕ),
    ∀ (hL : GoodList L),
    AllUniq L →
    let H : Hypermap (V3 × V3) := kcH V hfan
    ∀ (f : V3 × V3 → ℕ × ℕ),
    Set.BijOn f H.darts (HL L hL).darts →
    (∀ x ∈ H.darts, (HL L hL).faceMap (f x) = f (H.faceMap x)) →
    let vMap : ℕ → V3 := pulledBackVertex H f
    let dInv : ℕ × ℕ → V3 × V3 := pulledBackDart H f
    FaceDartTransport L H f vMap dInv →
    let τFn : List ℕ → ℝ := pulledBackSquander V H dInv
    FaceSquanderTransport V L H dInv τFn := by
  classical
  let : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
  intro V hfan L hL hUniq H f hbij hf vMap dInv hd_to_H τFn F hFL d hdF
  have hex : ∃ d' ∈ listPairs F, True := ⟨d, hdF, trivial⟩
  change (if h : ∃ d' ∈ listPairs F, True then tauVEF_p2 V (ESTD V) (H.face (dInv h.choose)) else 0)
    = _
  rw [dite_eq_left hex]
  obtain ⟨hd'F, _⟩ := hex.choose_spec
  obtain ⟨hx, hfx, _, _, _⟩ := hd_to_H hFL hdF
  obtain ⟨hx', hfx', _, _, _⟩ := hd_to_H hFL hd'F
  have hfl1 := face_HL_eq_listPairs hL hFL (hUniq F hFL) hdF
  have hfl2 := face_HL_eq_listPairs hL hFL (hUniq F hFL) hd'F
  have hfeq_HL : (HL L hL).face (f (dInv hex.choose)) = (HL L hL).face (f (dInv d)) := by
    rw [hfx, hfx', hfl1, hfl2]
  change orbitMap (HL L hL).faceMap (f (dInv hex.choose)) = orbitMap (HL L hL).faceMap (f (dInv
    d)) at hfeq_HL
  rw [iso_orbit_image H.faceMap_permutes hf hx',
    iso_orbit_image H.faceMap_permutes hf hx] at hfeq_HL
  have hfeq_H : H.face (dInv hex.choose) = H.face (dInv d) := by
    ext z; constructor
    · intro hz
      have : f z ∈ f '' H.face (dInv d) := hfeq_HL ▸ ⟨z, hz, rfl⟩
      obtain ⟨z', hz', hfz'⟩ := this
      rwa [← hbij.2.1 (H.face_subset_darts hx hz') (H.face_subset_darts hx' hz) hfz']
    · intro hz
      have : f z ∈ f '' H.face (dInv hex.choose) := hfeq_HL.symm ▸ ⟨z, hz, rfl⟩
      obtain ⟨z', hz', hfz'⟩ := this
      rwa [← hbij.2.1 (H.face_subset_darts hx' hz') (H.face_subset_darts hx hz) hfz']
  rw [hfeq_H]

private theorem transportWeightedAzimuth :
    letI : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
    ∀ (V : Set V3),
    ∀ (hfan : FAN 0 V (ESTD V)),
    ∀ (L : fgraph ℕ),
    let H : Hypermap (V3 × V3) := kcH V hfan
    LpFan V (ESTD V) →
    ∀ (f : V3 × V3 → ℕ × ℕ),
    let vMap : ℕ → V3 := pulledBackVertex H f
    let dInv : ℕ × ℕ → V3 × V3 := pulledBackDart H f
    FaceDartTransport L H f vMap dInv →
    let yFn : ℕ → ℝ := fun u => ‖vMap u‖
    let aFn : ℕ × ℕ → ℝ := fun d => azimDart V (ESTD V) (dInv d)
    let rFn : ℕ × ℕ → ℝ := fun d => aFn d * (1 + 50 / 13 * sol0 / (2 * Real.pi) * (yFn d.1 - 2))
    ∀ {F : List ℕ},
      F ∈ L →
        ∀ {d : ℕ × ℕ},
          d ∈ listPairs F → rFn d = lprhazimFan V (ESTD V) (dInv d) := by
  classical
  let : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
  intro V hfan L H hlpfan f vMap dInv hd_to_H yFn aFn rFn F hFL d hdF
  obtain ⟨hx, _, h1, _, _⟩ := hd_to_H hFL hdF
  have hbox := (az_ybox6 hlpfan (dartsTl_mem hx)).1
  have hb' : 2 ≤ ‖(dInv d).1‖ ∧ ‖(dInv d).1‖ ≤ 2 * h0 := by
    rw [az_two_mul_h0_eq]; exact hbox
  change azimDart V (ESTD V) (dInv d) * (1 + (50 / 13 : ℝ) * sol0 / (2 * Real.pi) * (‖vMap d.1‖ -
    2)) =
    lprhoFan (dInv d).1 * azimDart V (ESTD V) (dInv d)
  rw [h1, lprhoFan_eq_exact hb']
  have hln : lplnFan (dInv d).1 = (2.52 - ‖(dInv d).1‖) / 0.52 := by
    unfold lplnFan lpynFan lmfun
    have hh0 : h0 = 1.26 := rfl
    rw [ite_eq_left (by rw [hh0]; linarith [hbox.2]), hh0]; norm_num; ring
  rw [hln]; unfold lpConst1
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]; ring

private theorem faceSquanderNonnegative :
    letI : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
    ∀ (V : Set V3),
    ∀ (hfan : FAN 0 V (ESTD V)),
    lp_main_estimate →
    ∀ (L : fgraph ℕ),
    GoodList L →
    let H : Hypermap (V3 × V3) := kcH V hfan
    LpFan V (ESTD V) →
    Tame9a H →
    ∀ (f : V3 × V3 → ℕ × ℕ),
    let vMap : ℕ → V3 := pulledBackVertex H f
    let dInv : ℕ × ℕ → V3 × V3 := pulledBackDart H f
    FaceDartTransport L H f vMap dInv →
    let τFn : List ℕ → ℝ := pulledBackSquander V H dInv
    FaceSquanderTransport V L H dInv τFn →
    ∀ F ∈ L, 0 ≤ τFn F := by
  classical
  let : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
  intro V hfan hmain L hL H hlpfan h9 f vMap dInv hd_to_H τFn hτ_eq_face F hFL
  have hlp_ne : listPairs F ≠ [] :=
    faceListPairsNeNil hL hFL
  obtain ⟨d, hdF⟩ := List.exists_mem_of_ne_nil _ hlp_ne
  rw [hτ_eq_face hFL hdF]
  obtain ⟨hx, _, _, _, hfc⟩ := hd_to_H hFL hdF
  have h36 := h9 (dInv d) hx
  have h3456 : (H.face (dInv d)).ncard = 3 ∨ (H.face (dInv d)).ncard = 4 ∨
      (H.face (dInv d)).ncard = 5 ∨ (H.face (dInv d)).ncard = 6 := by omega
  rcases h3456 with h3 | h4 | h5 | h6
  · exact ineq_tau3_tauVEF_std V hlpfan hmain.2.1 (dInv d) ⟨hx, h3⟩
  · have h : 0.206 ≤ tauVEF_p2 V (ESTD V) (H.face (dInv d)) :=
      ineq_tau4_tauVEF_std V hlpfan hmain.1 (dInv d) ⟨hx, h4⟩
    norm_num at h; linarith
  · have h : 0.4819 ≤ tauVEF_p2 V (ESTD V) (H.face (dInv d)) :=
      ineq_tau5_tauVEF_std V hlpfan hmain.1 (dInv d) ⟨hx, h5⟩
    norm_num at h; linarith
  · have h : 0.712 ≤ tauVEF_p2 V (ESTD V) (H.face (dInv d)) :=
      ineq_tau6_tauVEF_std V hlpfan hmain.1 (dInv d) ⟨hx, h6⟩
    norm_num at h; linarith

private theorem nodeMapSendsNextToPrevious :
    letI : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
    ∀ (L : fgraph ℕ),
    ∀ (hL : GoodList L),
    AllUniq L →
    FaceNodePredecessor L hL := by
  classical
  let : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
  intro L hL hUniq F hFL j hj v vn vp
  have hpos : 0 < F.length := by omega
  have hj_p : (j + F.length - 1) % F.length < F.length := Nat.mod_lt _ hpos
  have hnxt : ((j + F.length - 1) % F.length + 1) % F.length = j := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j + F.length - 1 + 1 = j + F.length by
      omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hget_eq : ∀ (l : List ℕ) {a b : ℕ} (ha : a < l.length) (hb : b < l.length), a = b → l[a]'ha
    = l[b]'hb := by
    rintro _ _ _ _ _ rfl; rfl
  have hd_p : (vp, v) ∈ listPairs F := by
    have heq : (listPairs F)[(j + F.length - 1) % F.length]'(by rw [listPairs_length]; exact hj_p)
      = (vp, v) := by
      rw [listPairs_getElem hj_p]
      exact Prod.ext rfl (hget_eq F (Nat.mod_lt _ hpos) hj hnxt)
    rw [← heq]; exact List.getElem_mem _
  have hfn : (HL L hL).faceMap (vp, v) = (v, vn) := by
    have hp := Kepler.Text.Tame.Static.pow_faceMap_of_face hL hFL (hUniq F hFL) (hL.2.1 F hFL)
      ((j + F.length - 1) % F.length) 1 hj_p
    simp only [pow_one] at hp
    have h1 : F[((j + F.length - 1) % F.length + 1) % F.length]'(Nat.mod_lt _ hpos) = v :=
      hget_eq F (Nat.mod_lt _ hpos) hj hnxt
    have h2 : F[((j + F.length - 1) % F.length + 1 + 1) % F.length]'(Nat.mod_lt _ hpos) = vn :=
      hget_eq F (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) (by
        rw [Nat.add_mod ((j + F.length - 1) % F.length + 1) 1 F.length, hnxt]
        rw [Nat.add_mod j 1 F.length, Nat.mod_eq_of_lt hj])
    rw [h1] at hp; rw [h2] at hp; exact hp
  have hd_p_L : (vp, v) ∈ listOfDarts L := rxMemListDarts.mpr ⟨F, hFL, hd_p⟩
  have h1 := Kepler.Text.Tame.Static.nodeMap_faceMap_eq_edgeMap_HL hL (vp, v)
  rw [hfn, edgeMap_HL hL hd_p_L] at h1; exact h1

private theorem transportTriangleDartLengths :
    letI : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
    ∀ (V : Set V3),
    ∀ (hfan : FAN 0 V (ESTD V)),
    ∀ (L : fgraph ℕ),
    ∀ (hL : GoodList L),
    let H : Hypermap (V3 × V3) := kcH V hfan
    ∀ (f : V3 × V3 → ℕ × ℕ),
    (∀ x ∈ H.darts, (HL L hL).nodeMap (f x) = f (H.nodeMap x)) →
    let vMap : ℕ → V3 := pulledBackVertex H f
    (∀ x ∈ H.darts, vMap (f x).2 = x.2) →
    let dInv : ℕ × ℕ → V3 × V3 := pulledBackDart H f
    FaceDartTransport L H f vMap dInv →
    let yFn : ℕ → ℝ := fun u => ‖vMap u‖
    let eFn : ℕ × ℕ → ℝ := fun d => dist (vMap d.1) (vMap d.2)
    FaceNodePredecessor L hL →
    TriangleDartLengths V L H dInv yFn eFn := by
  classical
  let : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
  intro V hfan L hL H f hn vMap hvMap_snd dInv hd_to_H yFn eFn hnode_eq_of_face F hFL hlen j hj v vn
    vp x
  have hpos : 0 < F.length := by omega
  have hd_n : (v, vn) ∈ listPairs F := by
    rw [← listPairs_getElem hj]; exact List.getElem_mem _
  obtain ⟨hx, hfx, hv1, hv2, hfc⟩ := hd_to_H hFL hd_n
  have hnode_eq : (HL L hL).nodeMap (v, vn) = (v, vp) := hnode_eq_of_face hFL hj
  have hnode_H : (H.nodeMap x).2 = vMap vp := by
    have hfxL : f (H.nodeMap x) = (v, vp) := by rw [← hn x hx, hfx, hnode_eq]
    have h2 := hvMap_snd (H.nodeMap x) (H.nodeMap_permutes.apply_mem hx)
    rw [hfxL] at h2; exact h2.symm
  have hy1 := ys_eq_alt hfan (dartsTl_mem hx)
  have hsig : sigmaFan 0 V (ESTD V) x.1 x.2 = vMap vp :=
    (congrArg Prod.snd (nodeMapTl_apply (dartsTl_mem hx))).symm.trans hnode_H
  dsimp only at hv1 hv2
  refine ⟨hx, hfc.trans hlen,
    by simp only [y1Fan, yFn, hv1]; rfl,
    by simp only [y2Fan, yFn, hv2]; rfl,
    by rw [hy1.2.2.1, hsig],
    by rw [hy1.2.2.2.2.2]; change dist x.1 x.2 = dist (vMap v) (vMap vn); rw [hv1, hv2],
    by rw [hy1.2.2.2.2.1, hsig]; change dist x.1 (vMap vp) = dist (vMap v) (vMap vp); rw [hv1]⟩

private theorem totalFaceSquanderBound :
    letI : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
    ∀ (V : Set V3),
    ∀ (hfan : FAN 0 V (ESTD V)),
    Contravening V →
    ∀ (L : fgraph ℕ),
    ∀ (hL : GoodList L),
    AllUniq L →
    let H : Hypermap (V3 × V3) := kcH V hfan
    FullySurrounded V (ESTD V) →
    ∀ (f : V3 × V3 → ℕ × ℕ),
    Set.BijOn f H.darts (HL L hL).darts →
    (∀ x ∈ H.darts, (HL L hL).faceMap (f x) = f (H.faceMap x)) →
    let vMap : ℕ → V3 := pulledBackVertex H f
    let dInv : ℕ × ℕ → V3 × V3 := pulledBackDart H f
    (∀ x ∈ H.darts, dInv (f x) = x) →
    FaceDartTransport L H f vMap dInv →
    let τFn : List ℕ → ℝ := pulledBackSquander V H dInv
    FaceSquanderTransport V L H dInv τFn →
    0.551285598432530805 ≤ sol0 →
    (List.map τFn L).sum < 1.540659 := by
  classical
  let : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
  intro V hfan hc L hL hUniq H hfs f hbij hf vMap dInv hdInv_spec hd_to_H τFn hτ_eq_face
    hs0_lo
  have hface_disj_eq : ∀ {F₁ F₂ : List ℕ} (_ : F₁ ∈ L) (_ : F₂ ∈ L) {d : ℕ × ℕ},
      d ∈ listPairs F₁ → d ∈ listPairs F₂ → F₁ = F₂ := by
    intro F₁ F₂ h1 h2 d hd1 hd2
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h1
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h2
    have hpw := (List.nodup_flatten.mp hL.1).2
    have hne : i = j := by
      by_contra hij
      rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
      · have hdj :=
          List.pairwise_iff_getElem.mp hpw i j (by simpa using hi) (by simpa using hj) hlt
        exact hdj (by simpa using hd1) (by simpa using hd2)
      · have hdj :=
          List.pairwise_iff_getElem.mp hpw j i (by simpa using hj) (by simpa using hi) hgt
        exact hdj (by simpa using hd2) (by simpa using hd1)
    subst hne; rfl
  have hnodupL : L.Nodup := List.nodup_iff_getElem?_ne_getElem?.mpr fun i j hij hj heq => by
    have hi : i < L.length := Nat.lt_trans hij hj
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at heq
    have heq' : L[i]'hi = L[j]'hj := Option.some.inj heq
    have hlp_ne : listPairs (L[i]'hi) ≠ [] :=
      faceListPairsNeNil hL (List.getElem_mem hi)
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hlp_ne
    have hpw := (List.nodup_flatten.mp hL.1).2
    have hdj := List.pairwise_iff_getElem.mp hpw i j (by simpa using hi) (by simpa using hj) hij
    exact hdj (by simpa using hd) (by simpa [← heq'] using hd)
  have hsum_eq : (L.map τFn).sum = setSum H.faceSet (fun G => tauVEF_p2 V (ESTD V) G) := by
    have hfinFS : H.faceSet.Finite := H.faceSet_finite
    simp only [setSum, hfinFS, ↓reduceDIte]
    rw [← List.sum_toFinset _ hnodupL]
    let pickF : List ℕ → Set (V3 × V3) := fun F =>
      if h : ∃ d ∈ listPairs F, True then H.face (dInv h.choose) else ∅
    have hpick_eq : ∀ {F : List ℕ} (_ : F ∈ L) {d : ℕ × ℕ} (_ : d ∈ listPairs F),
        pickF F = H.face (dInv d) := fun {F} hFL {d} hdF => by
      have hex : ∃ d' ∈ listPairs F, True := ⟨d, hdF, trivial⟩
      change (if h : ∃ d' ∈ listPairs F, True then H.face (dInv h.choose) else ∅) = _
      rw [dite_eq_left hex]
      obtain ⟨hx, hfx, _, _, _⟩ := hd_to_H hFL hdF
      obtain ⟨hx', hfx', _, _, _⟩ := hd_to_H hFL hex.choose_spec.1
      have hfeq_HL : (HL L hL).face (f (dInv hex.choose)) = (HL L hL).face (f (dInv d)) := by
        rw [hfx, hfx', face_HL_eq_listPairs hL hFL (hUniq F hFL) hdF,
            face_HL_eq_listPairs hL hFL (hUniq F hFL) hex.choose_spec.1]
      change orbitMap (HL L hL).faceMap (f (dInv hex.choose)) = orbitMap (HL L hL).faceMap (f
        (dInv d)) at hfeq_HL
      rw [iso_orbit_image H.faceMap_permutes hf hx', iso_orbit_image H.faceMap_permutes hf hx]
        at hfeq_HL
      ext z; constructor
      · intro hz
        have : f z ∈ f '' orbitMap H.faceMap (dInv d) := by rw [← hfeq_HL]; exact ⟨z, hz, rfl⟩
        obtain ⟨z', hz', hfz'⟩ := this
        rwa [← hbij.2.1 (H.face_subset_darts hx hz') (H.face_subset_darts hx' hz) hfz']
      · intro hz
        have : f z ∈ f '' orbitMap H.faceMap (dInv hex.choose) := by rw [hfeq_HL]; exact ⟨z, hz,
          rfl⟩
        obtain ⟨z', hz', hfz'⟩ := this
        rwa [← hbij.2.1 (H.face_subset_darts hx' hz') (H.face_subset_darts hx hz) hfz']
    refine Finset.sum_bij (fun F _ => pickF F) ?_ ?_ ?_ ?_
    · intro F hF
      have hFL := List.mem_toFinset.mp hF
      obtain ⟨d, hdF⟩ := List.exists_mem_of_ne_nil _
        (faceListPairsNeNil hL hFL)
      rw [hpick_eq hFL hdF]
      exact hfinFS.mem_toFinset.mpr ⟨dInv d, (hd_to_H hFL hdF).1, rfl⟩
    · intro F₁ hF₁ F₂ hF₂ heq
      have h1 := List.mem_toFinset.mp hF₁; have h2 := List.mem_toFinset.mp hF₂
      obtain ⟨d₁, hd₁⟩ := List.exists_mem_of_ne_nil _
        (faceListPairsNeNil hL h1)
      obtain ⟨d₂, hd₂⟩ := List.exists_mem_of_ne_nil _
        (faceListPairsNeNil hL h2)
      rw [hpick_eq h1 hd₁, hpick_eq h2 hd₂] at heq
      obtain ⟨hx₁, hfx₁, _, _, _⟩ := hd_to_H h1 hd₁
      obtain ⟨hx₂, hfx₂, _, _, _⟩ := hd_to_H h2 hd₂
      have hd₂_in : d₂ ∈ (HL L hL).face (f (dInv d₁)) := by
        change d₂ ∈ orbitMap (HL L hL).faceMap (f (dInv d₁))
        rw [iso_orbit_image H.faceMap_permutes hf hx₁]
        change d₂ ∈ f '' H.face (dInv d₁)
        rw [heq]
        exact ⟨dInv d₂, Hypermap.mem_face_self H (dInv d₂), hfx₂⟩
      rw [hfx₁, face_HL_eq_listPairs hL h1 (hUniq F₁ h1) hd₁] at hd₂_in
      exact hface_disj_eq h1 h2 (show d₂ ∈ listPairs F₁ from hd₂_in) hd₂
    · intro G hG
      obtain ⟨x, hx, rfl⟩ := hfinFS.mem_toFinset.mp hG
      obtain ⟨F, hFL, hdF⟩ := rxMemListDarts.mp ((mem_darts_HL_iff hL).mp (hbij.1 hx))
      refine ⟨F, List.mem_toFinset.mpr hFL, ?_⟩
      rw [hpick_eq hFL hdF, hdInv_spec x hx]; rfl
    · intro F hF
      have hFL := List.mem_toFinset.mp hF
      obtain ⟨d, hdF⟩ := List.exists_mem_of_ne_nil _
        (faceListPairsNeNil hL hFL)
      rw [hpick_eq hFL hdF]
      exact hτ_eq_face hFL hdF
  have hup := sum_tauVEF_upper_bound V (ESTD V) hfan hfs (le_of_lt hc.2.2.1)
  have hp1 : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hp2 : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  rw [hsum_eq]; exact lt_of_le_of_lt hup (by norm_num at hs0_lo ⊢; linarith)

private theorem faceSquanderEqWeightedAzimuthSum :
    letI : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
    ∀ (V : Set V3),
    ∀ (hfan : FAN 0 V (ESTD V)),
    ∀ (L : fgraph ℕ),
    ∀ (hL : GoodList L),
    AllUniq L →
    let H : Hypermap (V3 × V3) := kcH V hfan
    LpFan V (ESTD V) →
    ∀ (f : V3 × V3 → ℕ × ℕ),
    Set.BijOn f H.darts (HL L hL).darts →
    (∀ x ∈ H.darts, (HL L hL).faceMap (f x) = f (H.faceMap x)) →
    let vMap : ℕ → V3 := pulledBackVertex H f
    let dInv : ℕ × ℕ → V3 × V3 := pulledBackDart H f
    (∀ x ∈ H.darts, dInv (f x) = x) →
    FaceDartTransport L H f vMap dInv →
    let yFn : ℕ → ℝ := fun u => ‖vMap u‖
    let aFn : ℕ × ℕ → ℝ := fun d => azimDart V (ESTD V) (dInv d)
    let rFn : ℕ × ℕ → ℝ := fun d => aFn d * (1 + 50 / 13 * sol0 / (2 * Real.pi) * (yFn d.1 - 2))
    let τFn : List ℕ → ℝ := pulledBackSquander V H dInv
    FaceSquanderTransport V L H dInv τFn →
    (∀ {F : List ℕ},
      F ∈ L →
        ∀ {d : ℕ × ℕ},
          d ∈ listPairs F → rFn d = lprhazimFan V (ESTD V) (dInv d)) →
    ∀ (F : List ℕ),
    F ∈ L →
    τFn F =
      (List.map rFn (listPairs F)).sum - (↑F.length - 2) * (Real.pi + sol0) := by
  classical
  let : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
  intro V hfan L hL hUniq H hlpfan f hbij hf vMap dInv hdInv_spec hd_to_H yFn aFn rFn τFn
    hτ_eq_face hr_eq_lpr F hFL
  have hlp_ne : listPairs F ≠ [] :=
    faceListPairsNeNil hL hFL
  obtain ⟨d0, hd0F⟩ := List.exists_mem_of_ne_nil _ hlp_ne
  obtain ⟨hx0, hfx0, _, _, hfc0⟩ := hd_to_H hFL hd0F
  rw [hτ_eq_face hFL hd0F]
  unfold tauVEF_p2
  have hfl := face_HL_eq_listPairs hL hFL (hUniq F hFL) hd0F
  have hfi : (HL L hL).face (f (dInv d0)) = f '' H.face (dInv d0) := iso_orbit_image
    H.faceMap_permutes hf hx0
  have hfinF : (H.face (dInv d0)).Finite := H.face_finite (dInv d0)
  have hsum_eq : setSum (H.face (dInv d0)) (fun x => azimDart V (ESTD V) x * (1 + sol0 / Real.pi
    * (1 - lmfun (hDart_p2 x)))) =
      ((listPairs F).map rFn).sum := by
    have hnd_lp : (listPairs F).Nodup :=
      Kepler.Text.Tame.Static.flatten_nodup_mem hL.1 (List.mem_map.mpr ⟨F, hFL, rfl⟩)
    simp only [setSum, hfinF, ↓reduceDIte]
    have hbij_f : ∑ x ∈ hfinF.toFinset, azimDart V (ESTD V) x * (1 + sol0 / Real.pi * (1 - lmfun
      (hDart_p2 x))) =
        ∑ d ∈ (listPairs F).toFinset, rFn d := by
      refine Finset.sum_bij (fun x _ => f x) ?_ ?_ ?_ ?_
      · intro x hx
        have hxf : f x ∈ {e | e ∈ listPairs F} := by rw [← hfl, ← hfx0, hfi]; exact ⟨x,
          hfinF.mem_toFinset.mp hx, rfl⟩
        exact List.mem_toFinset.mpr hxf
      · intro a ha b hb hab
        exact hbij.2.1 (H.face_subset_darts hx0 (hfinF.mem_toFinset.mp ha))
          (H.face_subset_darts hx0 (hfinF.mem_toFinset.mp hb)) hab
      · intro d hd
        have hdm : d ∈ listPairs F := List.mem_toFinset.mp hd
        have : d ∈ f '' H.face (dInv d0) := by rw [← hfi, hfx0, hfl]; exact hdm
        obtain ⟨x, hx, hfx⟩ := this
        exact ⟨x, hfinF.mem_toFinset.mpr hx, hfx⟩
      · intro x hx
        have hxf : f x ∈ listPairs F := by
          change f x ∈ {e | e ∈ listPairs F}; rw [← hfl, ← hfx0, hfi]; exact ⟨x,
            hfinF.mem_toFinset.mp hx, rfl⟩
        rw [hr_eq_lpr hFL hxf, hdInv_spec x (H.face_subset_darts hx0 (hfinF.mem_toFinset.mp
          hx))]
        have hbox := (az_ybox6 hlpfan (dartsTl_mem (H.face_subset_darts hx0
          (hfinF.mem_toFinset.mp hx)))).1
        have hb' : 2 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 2 * h0 := by
          rw [az_two_mul_h0_eq]; exact hbox
        change azimDart V (ESTD V) x * (1 + sol0 / Real.pi * (1 - lmfun (‖x.1‖ / 2))) = lprhoFan
          x.1 * azimDart V (ESTD V) x
        rw [lprhoFan_eq_exact hb']; unfold lplnFan lpynFan lpConst1; ring
    rw [hbij_f, List.sum_toFinset _ hnd_lp]
  rw [hsum_eq, hfc0]; ring

private theorem nodeAzimuthSum :
    letI : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
    ∀ (V : Set V3),
    ∀ (hfan : FAN 0 V (ESTD V)),
    ∀ (L : fgraph ℕ),
    ∀ (hL : GoodList L),
    GoodListNodesStatic L hL →
    let H : Hypermap (V3 × V3) := kcH V hfan
    FullySurrounded V (ESTD V) →
    ∀ (f : V3 × V3 → ℕ × ℕ),
    Set.BijOn f H.darts (HL L hL).darts →
    (∀ x ∈ H.darts, (HL L hL).nodeMap (f x) = f (H.nodeMap x)) →
    let vMap : ℕ → V3 := pulledBackVertex H f
    let dInv : ℕ × ℕ → V3 × V3 := pulledBackDart H f
    (∀ x ∈ H.darts, dInv (f x) = x) →
    FaceDartTransport L H f vMap dInv →
    let aFn : ℕ × ℕ → ℝ := fun d => azimDart V (ESTD V) (dInv d)
    ∀ (u : ℕ),
    u ∈ vertsF L →
    (((listOfDarts L).filter (fun d => Nat.beq d.1 u)).map aFn).sum =
      2 * Real.pi := by
  classical
  let : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
  intro V hfan L hL hGN H hfs f hbij hn vMap dInv hdInv_spec hd_to_H aFn u hu
  obtain ⟨F, hFL, huF⟩ := az_mem_vertsF_iff.mp hu
  obtain ⟨d0, hd0F, hd01⟩ := az_listPairs_fst_mem huF
  obtain ⟨hx0, hfx0, _, _, _⟩ := hd_to_H hFL hd0F
  have hnd_L : (listOfDarts L).Nodup := hL.1
  have hfib := node_HL_eq_fiber hL hGN (rxMemListDarts.mpr ⟨F, hFL, hd0F⟩)
  have hfinN : (H.node (dInv d0)).Finite := orbitMap_finite H.nodeMap_permutes (dInv d0)
  have hni := iso_orbit_image H.nodeMap_permutes hn hx0
  rw [← SUM_AZIM_DART_NODE_TL hfan (dartsTl_mem hx0) (fun y hy _ => hfs y hy)]
  change (((listOfDarts L).filter (fun d => Nat.beq d.1 u)).map aFn).sum = setSum (H.node (dInv
    d0)) _
  rw [setSum, dite_eq_left hfinN]
  rw [← List.sum_toFinset _ (hnd_L.filter _)]
  symm
  refine Finset.sum_bij (fun x _ => f x) ?_ ?_ ?_ ?_
  · intro x hx
    have hxf : f x ∈ (HL L hL).node (f (dInv d0)) := by
      change f x ∈ orbitMap (HL L hL).nodeMap (f (dInv d0))
      rw [hni]; exact ⟨x, hfinN.mem_toFinset.mp hx, rfl⟩
    rw [hfx0, hfib] at hxf
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hxf.1, Nat.beq_eq.mpr (hxf.2.trans hd01)⟩)
  · intro a ha b hb hab
    exact hbij.2.1 (H.node_subset_darts hx0 (hfinN.mem_toFinset.mp ha))
      (H.node_subset_darts hx0 (hfinN.mem_toFinset.mp hb)) hab
  · intro d hd
    obtain ⟨hdL, hd1⟩ := List.mem_filter.mp (List.mem_toFinset.mp hd)
    have hdn : d ∈ (HL L hL).node (f (dInv d0)) := by rw [hfx0, hfib]; exact ⟨hdL,
      (Nat.beq_eq.mp hd1).trans hd01.symm⟩
    change d ∈ orbitMap (HL L hL).nodeMap (f (dInv d0)) at hdn
    rw [hni] at hdn; obtain ⟨x, hx, hfx⟩ := hdn
    exact ⟨x, hfinN.mem_toFinset.mpr hx, hfx⟩
  · intro x hx
    have hxN : x ∈ H.darts := H.node_subset_darts hx0 (hfinN.mem_toFinset.mp hx)
    change azimDart V (ESTD V) x = aFn (f x)
    simp only [aFn, hdInv_spec x hxN]

private theorem triangleAzimuthSquanderLower :
    letI : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
    ∀ (V : Set V3),
    ∀ (hfan : FAN 0 V (ESTD V)),
    LpIneqs →
    lp_main_estimate →
    ∀ (L : fgraph ℕ),
    let H : Hypermap (V3 × V3) := kcH V hfan
    LpFan V (ESTD V) →
    FullySurrounded V (ESTD V) →
    ∀ (f : V3 × V3 → ℕ × ℕ),
    let vMap : ℕ → V3 := pulledBackVertex H f
    let dInv : ℕ × ℕ → V3 × V3 := pulledBackDart H f
    FaceDartTransport L H f vMap dInv →
    let aFn : ℕ × ℕ → ℝ := fun d => azimDart V (ESTD V) (dInv d)
    let τFn : List ℕ → ℝ := pulledBackSquander V H dInv
    FaceSquanderTransport V L H dInv τFn →
    ∀ (F : List ℕ),
    F ∈ L →
    F.length = 3 →
    ∀ (d : ℕ × ℕ),
    d ∈ listPairs F →
    0.77 ≤ τFn F + 0.626 * aFn d := by
  classical
  let : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
  intro V hfan hlpineq hmain L H hlpfan hfs f vMap dInv hd_to_H aFn τFn hτ_eq_face F hFL h3 d
    hdF
  set x := dInv d
  obtain ⟨hx, _, _, _, hfc⟩ := hd_to_H hFL hdF
  have hfc3 : (H.face x).ncard = 3 := hfc.trans h3
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := az_ybox6 hlpfan (dartsTl_mem hx)
  have htau := az_dart3_tau_eq_taum hlpfan hmain ⟨hx, hfc3⟩
  have haz : azimDart V (ESTD V) x = dihY (y1Fan x) (y2Fan x) (y3Fan V (ESTD V) x) (y4pFan V
    (ESTD V) x) (y5Fan V (ESTD V) x) (y6Fan x) :=
    azimDart_eq_dihY_clean hfan hfs (dartsTl_mem hx)
  rw [show y4pFan V (ESTD V) x = y4Fan V (ESTD V) x from y4p_eq_y4 hfan ⟨hx, hfc3⟩] at haz
  have hlp := hlpineq "3296257235" (by decide) _ _ _ _ _ _
    (az_up02 b1) (az_up02 b2) (az_up02 b3) (az_up02 b4) (az_up02 b5) (az_up02 b6)
  have htau' : tauVEF_p2 V (ESTD V) (H.face x) =
      taum (y1Fan x) (y2Fan x) (y3Fan V (ESTD V) x) (y4Fan V (ESTD V) x) (y5Fan V (ESTD V) x)
        (y6Fan x) := htau
  rw [hτ_eq_face hFL hdF, htau']; change (0.77 : ℝ) ≤ _ + 0.626 * azimDart V (ESTD V) x
  rw [haz]; norm_num at hlp ⊢; linarith

private theorem triangleAzimuthSquanderUpper :
    letI : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
    ∀ (V : Set V3),
    ∀ (hfan : FAN 0 V (ESTD V)),
    LpIneqs →
    lp_main_estimate →
    ∀ (L : fgraph ℕ),
    let H : Hypermap (V3 × V3) := kcH V hfan
    LpFan V (ESTD V) →
    FullySurrounded V (ESTD V) →
    ∀ (f : V3 × V3 → ℕ × ℕ),
    let vMap : ℕ → V3 := pulledBackVertex H f
    let dInv : ℕ × ℕ → V3 × V3 := pulledBackDart H f
    FaceDartTransport L H f vMap dInv →
    let aFn : ℕ × ℕ → ℝ := fun d => azimDart V (ESTD V) (dInv d)
    let τFn : List ℕ → ℝ := pulledBackSquander V H dInv
    FaceSquanderTransport V L H dInv τFn →
    ∀ (F : List ℕ),
    F ∈ L →
    F.length = 3 →
    ∀ (d : ℕ × ℕ),
    d ∈ listPairs F →
    -0.32 ≤ τFn F - 0.259 * aFn d := by
  classical
  let : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
  intro V hfan hlpineq hmain L H hlpfan hfs f vMap dInv hd_to_H aFn τFn hτ_eq_face F hFL h3 d
    hdF
  set x := dInv d
  obtain ⟨hx, _, _, _, hfc⟩ := hd_to_H hFL hdF
  have hfc3 : (H.face x).ncard = 3 := hfc.trans h3
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := az_ybox6 hlpfan (dartsTl_mem hx)
  have htau := az_dart3_tau_eq_taum hlpfan hmain ⟨hx, hfc3⟩
  have haz : azimDart V (ESTD V) x = dihY (y1Fan x) (y2Fan x) (y3Fan V (ESTD V) x) (y4pFan V
    (ESTD V) x) (y5Fan V (ESTD V) x) (y6Fan x) :=
    azimDart_eq_dihY_clean hfan hfs (dartsTl_mem hx)
  rw [show y4pFan V (ESTD V) x = y4Fan V (ESTD V) x from y4p_eq_y4 hfan ⟨hx, hfc3⟩] at haz
  have hlp := hlpineq "8519146937" (by decide) _ _ _ _ _ _
    (az_up02 b1) (az_up02 b2) (az_up02 b3) (az_up02 b4) (az_up02 b5) (az_up02 b6)
  have htau' : tauVEF_p2 V (ESTD V) (H.face x) =
      taum (y1Fan x) (y2Fan x) (y3Fan V (ESTD V) x) (y4Fan V (ESTD V) x) (y5Fan V (ESTD V) x)
        (y6Fan x) := htau
  rw [hτ_eq_face hFL hdF, htau']; change (-0.32 : ℝ) ≤ _ - 0.259 * azimDart V (ESTD V) x
  rw [haz]; norm_num at hlp ⊢; linarith

private theorem triangleAzimuthSquanderWideUpper :
    letI : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
    ∀ (V : Set V3),
    ∀ (hfan : FAN 0 V (ESTD V)),
    LpIneqs →
    lp_main_estimate →
    ∀ (L : fgraph ℕ),
    let H : Hypermap (V3 × V3) := kcH V hfan
    LpFan V (ESTD V) →
    FullySurrounded V (ESTD V) →
    ∀ (f : V3 × V3 → ℕ × ℕ),
    let vMap : ℕ → V3 := pulledBackVertex H f
    let dInv : ℕ × ℕ → V3 × V3 := pulledBackDart H f
    FaceDartTransport L H f vMap dInv →
    let aFn : ℕ × ℕ → ℝ := fun d => azimDart V (ESTD V) (dInv d)
    let τFn : List ℕ → ℝ := pulledBackSquander V H dInv
    FaceSquanderTransport V L H dInv τFn →
    ∀ (F : List ℕ),
    F ∈ L →
    F.length = 3 →
    ∀ (d : ℕ × ℕ),
    d ∈ listPairs F →
    -0.724 ≤ τFn F - 0.507 * aFn d := by
  classical
  let : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
  intro V hfan hlpineq hmain L H hlpfan hfs f vMap dInv hd_to_H aFn τFn hτ_eq_face F hFL h3 d
    hdF
  set x := dInv d
  obtain ⟨hx, _, _, _, hfc⟩ := hd_to_H hFL hdF
  have hfc3 : (H.face x).ncard = 3 := hfc.trans h3
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := az_ybox6 hlpfan (dartsTl_mem hx)
  have htau := az_dart3_tau_eq_taum hlpfan hmain ⟨hx, hfc3⟩
  have haz : azimDart V (ESTD V) x = dihY (y1Fan x) (y2Fan x) (y3Fan V (ESTD V) x) (y4pFan V
    (ESTD V) x) (y5Fan V (ESTD V) x) (y6Fan x) :=
    azimDart_eq_dihY_clean hfan hfs (dartsTl_mem hx)
  rw [show y4pFan V (ESTD V) x = y4Fan V (ESTD V) x from y4p_eq_y4 hfan ⟨hx, hfc3⟩] at haz
  have hlp := hlpineq "4667071578" (by decide) _ _ _ _ _ _
    (az_up02 b1) (az_up02 b2) (az_up02 b3) (az_up02 b4) (az_up02 b5) (az_up02 b6)
  have htau' : tauVEF_p2 V (ESTD V) (H.face x) =
      taum (y1Fan x) (y2Fan x) (y3Fan V (ESTD V) x) (y4Fan V (ESTD V) x) (y5Fan V (ESTD V) x)
        (y6Fan x) := htau
  rw [hτ_eq_face hFL hdF, htau']; change (-0.724 : ℝ) ≤ _ - 0.507 * azimDart V (ESTD V) x
  rw [haz]; norm_num at hlp ⊢; linarith

private theorem triangleFaceSquanderBound112 :
    letI : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
    ∀ (V : Set V3),
    ∀ (hfan : FAN 0 V (ESTD V)),
    LpIneqs →
    lp_main_estimate →
    ∀ (L : fgraph ℕ),
    let H : Hypermap (V3 × V3) := kcH V hfan
    LpFan V (ESTD V) →
    ∀ (f : V3 × V3 → ℕ × ℕ),
    let vMap : ℕ → V3 := pulledBackVertex H f
    let dInv : ℕ × ℕ → V3 × V3 := pulledBackDart H f
    let yFn : ℕ → ℝ := fun u => ‖vMap u‖
    let eFn : ℕ × ℕ → ℝ := fun d => dist (vMap d.1) (vMap d.2)
    let τFn : List ℕ → ℝ := pulledBackSquander V H dInv
    FaceSquanderTransport V L H dInv τFn →
    TriangleDartLengths V L H dInv yFn eFn →
    ∀ (F : List ℕ),
    F ∈ L →
    F.length = 3 →
    ∀ (j : ℕ),
    ∀ (hj : j < F.length),
    let v := F[j]'hj
    let vn := F[(j + 1) % F.length]'(Nat.mod_lt _ (by omega))
    let vp := F[(j + F.length - 1) % F.length]'(Nat.mod_lt _ (by omega))
    (-1.581 : ℝ) ≤
      τFn F - 0.18 * (yFn v + yFn vn + yFn vp) -
        0.125 * (eFn (v, vn) + eFn (v, vp)) := by
  classical
  let : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
  intro V hfan hlpineq hmain L H hlpfan f vMap dInv yFn eFn τFn hτ_eq_face hdart_tri_y F hFL
    h3 j hj
  obtain ⟨hx, hfc3, hy1, hy2, hy3, hy6, hy5⟩ := hdart_tri_y hFL h3 hj
  have hd_n : (F[j]'hj, F[(j + 1) % F.length]'(Nat.mod_lt _ (by omega))) ∈ listPairs F := by
    rw [← listPairs_getElem hj]; exact List.getElem_mem _
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := az_ybox6 hlpfan (dartsTl_mem hx)
  have htau := az_dart3_tau_eq_taum hlpfan hmain ⟨hx, hfc3⟩
  have hgt := hlpineq "1395142356" (by decide) _ _ _ _ _ _
    (az_up02 b1) (az_up02 b2) (az_up02 b3) (az_up02 b4) (az_up02 b5) (az_up02 b6)
  dsimp only
  have htau' : tauVEF_p2 V (ESTD V) (H.face (dInv (F[j]'hj, F[(j + 1) % F.length]'(Nat.mod_lt _
    (by omega))))) = _ := htau
  rw [hτ_eq_face hFL hd_n, htau']
  rw [hy1, hy2, hy3, hy6, hy5] at hgt ⊢
  norm_num at hgt ⊢; linarith [b4.1]

private theorem triangleWeightedAzimuthBound107 :
    letI : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
    ∀ (V : Set V3),
    ∀ (hfan : FAN 0 V (ESTD V)),
    LpIneqs →
    ∀ (L : fgraph ℕ),
    let H : Hypermap (V3 × V3) := kcH V hfan
    LpFan V (ESTD V) →
    FullySurrounded V (ESTD V) →
    V ⊆ ballAnnulus →
    ∀ (f : V3 × V3 → ℕ × ℕ),
    let vMap : ℕ → V3 := pulledBackVertex H f
    let dInv : ℕ × ℕ → V3 × V3 := pulledBackDart H f
    let yFn : ℕ → ℝ := fun u => ‖vMap u‖
    let eFn : ℕ × ℕ → ℝ := fun d => dist (vMap d.1) (vMap d.2)
    let aFn : ℕ × ℕ → ℝ := fun d => azimDart V (ESTD V) (dInv d)
    let rFn : ℕ × ℕ → ℝ := fun d => aFn d * (1 + 50 / 13 * sol0 / (2 * Real.pi) * (yFn d.1 - 2))
    (∀ {F : List ℕ},
      F ∈ L →
        ∀ {d : ℕ × ℕ},
          d ∈ listPairs F → rFn d = lprhazimFan V (ESTD V) (dInv d)) →
    TriangleDartLengths V L H dInv yFn eFn →
    ∀ (F : List ℕ),
    F ∈ L →
    F.length = 3 →
    ∀ (j : ℕ),
    ∀ (hj : j < F.length),
    let v := F[j]'hj
    let vn := F[(j + 1) % F.length]'(Nat.mod_lt _ (by omega))
    let vp := F[(j + F.length - 1) % F.length]'(Nat.mod_lt _ (by omega))
    2.942 ≤
      rFn (v, vn) + 0.3639 * (yFn vn + yFn vp + eFn (v, vn) + eFn (v, vp)) -
        0.6 * yFn v := by
  classical
  let : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
  intro V hfan hlpineq L H hlpfan hfs hsub f vMap dInv yFn eFn aFn rFn hr_eq_lpr hdart_tri_y F
    hFL h3 j hj
  obtain ⟨hx, hfc3, hy1, hy2, hy3, hy6, hy5⟩ := hdart_tri_y hFL h3 hj
  set x := dInv (F[j]'hj, F[(j + 1) % F.length]'(Nat.mod_lt _ (by omega)))
  have hd_n : (F[j]'hj, F[(j + 1) % F.length]'(Nat.mod_lt _ (by omega))) ∈ listPairs F := by
    rw [← listPairs_getElem hj]; exact List.getElem_mem _
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := az_ybox6 hlpfan (dartsTl_mem hx)
  have hrh : lprhazimFan V (ESTD V) x = rhazim (y1Fan x) (y2Fan x) (y3Fan V (ESTD V) x) (y4pFan
    V (ESTD V) x) (y5Fan V (ESTD V) x) (y6Fan x) :=
    rhazimFan_eq_rhazim_clean hfan hfs hsub (dartsTl_mem hx)
  rw [show y4pFan V (ESTD V) x = y4Fan V (ESTD V) x from y4p_eq_y4 hfan ⟨hx, hfc3⟩] at hrh
  have hgt := hlpineq "5957966880" (by decide) _ _ _ _ _ _
    (az_up02 b1) (az_up02 b2) (az_up02 b3) (az_up02 b4) (az_up02 b5) (az_up02 b6)
  dsimp only
  rw [hr_eq_lpr hFL hd_n, hrh]
  rw [hy1, hy2, hy3, hy6, hy5] at hgt ⊢
  norm_num at hgt ⊢; linarith [b4.1]

private theorem nontriangleAzimuthBound106 :
    letI : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
    ∀ (V : Set V3),
    ∀ (hfan : FAN 0 V (ESTD V)),
    LpIneqs →
    ∀ (L : fgraph ℕ),
    ∀ (hL : GoodList L),
    let H : Hypermap (V3 × V3) := kcH V hfan
    LpFan V (ESTD V) →
    ∀ (f : V3 × V3 → ℕ × ℕ),
    (∀ x ∈ H.darts, (HL L hL).nodeMap (f x) = f (H.nodeMap x)) →
    let vMap : ℕ → V3 := pulledBackVertex H f
    (∀ x ∈ H.darts, vMap (f x).2 = x.2) →
    let dInv : ℕ × ℕ → V3 × V3 := pulledBackDart H f
    FaceDartTransport L H f vMap dInv →
    let yFn : ℕ → ℝ := fun u => ‖vMap u‖
    let eFn : ℕ × ℕ → ℝ := fun d => dist (vMap d.1) (vMap d.2)
    let aFn : ℕ × ℕ → ℝ := fun d => azimDart V (ESTD V) (dInv d)
    FaceNodePredecessor L hL →
    ∀ (F : List ℕ),
    F ∈ L →
    3 < F.length →
    ∀ (j : ℕ),
    ∀ (hj : j < F.length),
    let v := F[j]'hj
    let vn := F[(j + 1) % F.length]'(Nat.mod_lt _ (by omega))
    let vp := F[(j + F.length - 1) % F.length]'(Nat.mod_lt _ (by omega))
    4.215 ≤
      aFn (v, vn) + 0.402 * (yFn vn + yFn vp + eFn (v, vn) + eFn (v, vp)) -
        0.315 * yFn v := by
  classical
  let : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
  intro V hfan hlpineq L hL H hlpfan f hn vMap hvMap_snd dInv hd_to_H yFn eFn aFn
    hnode_eq_of_face F hFL hgt j hj
  let v := F[j]'hj
  let vn := F[(j + 1) % F.length]'(Nat.mod_lt _ (by omega))
  let vp := F[(j + F.length - 1) % F.length]'(Nat.mod_lt _ (by omega))
  let x := dInv (v, vn)
  have hd_n : (v, vn) ∈ listPairs F := by
    rw [← listPairs_getElem hj]
    exact List.getElem_mem _
  obtain ⟨hx, hfx, hv1, hv2, hfc⟩ := hd_to_H hFL hd_n
  have hncard : 3 < (H.face x).ncard := by
    change 3 < (H.face (dInv (v, vn))).ncard
    rw [hfc]
    exact hgt
  have h := az_per_dart_ineq106 hlpfan hlpineq (dartsTl_mem hx) hncard
  have hnode_H : (H.nodeMap x).2 = vMap vp := by
    have hfxL : f (H.nodeMap x) = (v, vp) := by
      rw [← hn _ hx, hfx]
      exact hnode_eq_of_face hFL hj
    have h2 := hvMap_snd _ (H.nodeMap_permutes.apply_mem hx)
    rw [hfxL] at h2
    exact h2.symm
  have hy1 := ys_eq_alt hfan (dartsTl_mem hx)
  have hsig : sigmaFan 0 V (ESTD V) x.1 x.2 = vMap vp :=
    (congrArg Prod.snd (nodeMapTl_apply (dartsTl_mem hx))).symm.trans hnode_H
  change vMap v = x.1 at hv1
  change vMap vn = x.2 at hv2
  rw [show y1Fan x = yFn v by simp only [y1Fan, yFn, hv1],
      show y2Fan x = yFn vn by simp only [y2Fan, yFn, hv2],
      show y3Fan V (ESTD V) x = yFn vp by rw [hy1.2.2.1, hsig],
      show y6Fan x = eFn (v, vn) by
        rw [hy1.2.2.2.2.2]
        change dist x.1 x.2 = dist (vMap v) (vMap vn)
        rw [hv1, hv2],
      show y5Fan V (ESTD V) x = eFn (v, vp) by
        rw [hy1.2.2.2.2.1, hsig]
        change dist x.1 (vMap vp) = dist (vMap v) (vMap vp)
        rw [hv1]] at h
  change (4.215 : ℝ) ≤
    aFn (v, vn) + 0.402 * (yFn vn + yFn vp + eFn (v, vn) + eFn (v, vp)) - 0.315 * yFn v
  change (4.215 : ℝ) ≤
    aFn (v, vn) + 0.402 * (yFn vn + yFn vp + eFn (v, vp) + eFn (v, vn)) - 0.315 * yFn v at h
  linarith only [h]

/-- **Master `AzimTauWitness` Constructor (`azimTauWitness_of_contravening`)**:
Given a contravening fan `(V, ESTD V)`, `LpIneqs`, `lp_main_estimate`, and an isomorphism
`(kcH V hfan).Iso (HL L hL)` to a `GoodList` `AllUniq` `GoodListNodesStatic` `fgraph ℕ` `L`,
builds an `AzimTauWitness L` directly reusing `StarAgg` / `PentCut3Way` / `VertexStarLP` /
`Jgtdebu`. -/
theorem azimTauWitness_of_contravening
    (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    (htp : @StaticTamePlanarHypermap (V3 × V3) Kepler.Text.dartDecEq3 (kcH V hfan))
    (hS7 : @AdmissibleS7Hypermap (V3 × V3) Kepler.Text.dartDecEq3 (kcH V hfan)
      (wtFloorUnif (fun f => tauVEF_p2 V (ESTD V) f)))
    {L : fgraph ℕ} {hL : GoodList L} (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hiso : @Hypermap.Iso (V3 × V3) Kepler.Text.dartDecEq3 (ℕ × ℕ) _ (kcH V hfan) (HL L hL)) :
    Nonempty (AzimTauWitness L) := by
  classical
  let : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
  set H := kcH V hfan
  have hlpfan : LpFan V (ESTD V) := contravening_lp_fan_of_fan V hfan hc
  have hfs : FullySurrounded V (ESTD V) := hlpfan.2.1
  have hsub : V ⊆ ballAnnulus := hlpfan.2.2.2.1
  have h9 : Tame9a H := kcTame9a V hfan hc
  obtain ⟨f, hbij, hcomm⟩ := hiso
  have hn : ∀ x ∈ H.darts, (HL L hL).nodeMap (f x) = f (H.nodeMap x) := fun x hx => (hcomm x hx).2.1
  have hf : ∀ x ∈ H.darts, (HL L hL).faceMap (f x) = f (H.faceMap x) := fun x hx => (hcomm x hx).2.2
  have he : ∀ x ∈ H.darts, (HL L hL).edgeMap (f x) = f (H.edgeMap x) := fun x hx => (hcomm x hx).1
  -- Extract the exact integer weight `wL` matching `wtFloorUnif (tauVEF_p2 V (ESTD V))` on faces!
  obtain ⟨_, _, _, _, _, wL, hw_adm, hw_lt, hw_eq⟩ :=
    tameTightS7_fgraph_of_hypermap_s7_with_w htp hS7 hUniq hGN hbij hcomm
  -- Build canonical vertex map `vMap : ℕ → V3` with `vMap (f x).1 = x.1` and `vMap (f x).2 = x.2`.
  let vMap := pulledBackVertex H f
  have hvMap_fst : ∀ x ∈ H.darts, vMap (f x).1 = x.1 :=
    @pullbackFirstVertex V hfan L hL hGN f hbij hn
  have hvMap_snd : ∀ x ∈ H.darts, vMap (f x).2 = x.2 :=
    @pullbackSecondVertex V hfan L hL f hbij he hvMap_fst
  -- Pull back darts `d ∈ listPairs F` uniquely to `H.darts`.
  let dInv := pulledBackDart H f
  have hdInv_spec : ∀ x ∈ H.darts, dInv (f x) = x :=
    @pullbackDartInverse V hfan L hL f hbij
  have hd_to_H : FaceDartTransport L H f vMap dInv :=
    @transportFaceDart V hfan L hL hUniq f hbij hf hvMap_fst hvMap_snd hdInv_spec
  -- Define `a, r, τ, y, e`.
  let yFn : ℕ → ℝ := fun u => ‖vMap u‖
  let eFn : ℕ × ℕ → ℝ := fun d => dist (vMap d.1) (vMap d.2)
  let aFn : ℕ × ℕ → ℝ := fun d => azimDart V (ESTD V) (dInv d)
  let rFn : ℕ × ℕ → ℝ := fun d => aFn d * (1 + ((50 / 13 : ℝ) * sol0 / (2 * Real.pi)) * (yFn d.1 -
    2))
  let τFn := pulledBackSquander V H dInv
  have hτ_eq_face : FaceSquanderTransport V L H dInv τFn :=
    @transportFaceSquander V hfan L hL hUniq f hbij hf hd_to_H
  have hr_eq_lpr : ∀ {F : List ℕ} (_ : F ∈ L) {d : ℕ × ℕ} (_ : d ∈ listPairs F),
      rFn d = lprhazimFan V (ESTD V) (dInv d) :=
    @transportWeightedAzimuth V hfan L hlpfan f hd_to_H
  have hτ_nn : ∀ F ∈ L, 0 ≤ τFn F :=
    @faceSquanderNonnegative V hfan hmain L hL hlpfan h9 f hd_to_H hτ_eq_face
  have hpi_b := pi_bounds_d20
  have hs0_b := sol0_bounds_d18
  have hs0_lo : (0.551285598432530805 : ℝ) ≤ sol0 := by
    have : (sol0LoQ : ℝ) = 0.551285598432530805 := by unfold sol0LoQ; norm_num
    linarith [hs0_b.1]
  have hs0_hi : sol0 ≤ (0.551285598432530811 : ℝ) := by
    have : (sol0HiQ : ℝ) = 0.551285598432530811 := by unfold sol0HiQ; norm_num
    linarith [hs0_b.2]
  have hnode_eq_of_face : FaceNodePredecessor L hL :=
    @nodeMapSendsNextToPrevious L hL hUniq
  have hdart_tri_y : TriangleDartLengths V L H dInv yFn eFn :=
    @transportTriangleDartLengths V hfan L hL f hn hvMap_snd hd_to_H hnode_eq_of_face
  -- Build `AzimTauWitness L`!
  refine ⟨{
    a := aFn
    r := rFn
    τ := τFn
    y := yFn
    e := eFn
    s0 := sol0
    w := wL
    hs0_lo := hs0_lo
    hs0_hi := hs0_hi
    hw_adm := hw_adm
    hw_lt := hw_lt
    hw_le := fun F hFL => by
      have hlp_ne : listPairs F ≠ [] :=
        faceListPairsNeNil hL hFL
      obtain ⟨d, hdF⟩ := List.exists_mem_of_ne_nil _ hlp_ne
      obtain ⟨hx, hfx, _, _, _⟩ := hd_to_H hFL hdF
      rw [hw_eq F hFL (dInv d) hx (by rw [hfx]; exact hdF), hτ_eq_face hFL hdF]
      have hnn : 0 ≤ tauVEF_p2 V (ESTD V) (H.face (dInv d)) := by
        rw [← hτ_eq_face hFL hdF]; exact hτ_nn F hFL
      exact az_nfloor_le 10000 _ (mul_nonneg (by norm_num) hnn)
    hτ_nn := hτ_nn
    hτ_quad := fun F hFL h4 => by
      have hlp_ne : listPairs F ≠ [] :=
        faceListPairsNeNil hL hFL
      obtain ⟨d, hdF⟩ := List.exists_mem_of_ne_nil _ hlp_ne
      obtain ⟨hx, _, _, _, hfc⟩ := hd_to_H hFL hdF
      rw [hτ_eq_face hFL hdF]
      have h := ineq_tau4_tauVEF_std V hlpfan hmain.1 (dInv d) ⟨hx, hfc.trans h4⟩
      have h' : (0.206 : ℝ) ≤ tauVEF_p2 V (ESTD V) (H.face (dInv d)) := h
      norm_num at h' ⊢; linarith
    hτ_pent := fun F hFL h5 => by
      have hlp_ne : listPairs F ≠ [] :=
        faceListPairsNeNil hL hFL
      obtain ⟨d, hdF⟩ := List.exists_mem_of_ne_nil _ hlp_ne
      obtain ⟨hx, _, _, _, hfc⟩ := hd_to_H hFL hdF
      rw [hτ_eq_face hFL hdF]
      exact ineq_tau5_tauVEF_std V hlpfan hmain.1 (dInv d) ⟨hx, hfc.trans h5⟩
    hτ_hex := fun F hFL h6 => by
      have hlp_ne : listPairs F ≠ [] :=
        faceListPairsNeNil hL hFL
      obtain ⟨d, hdF⟩ := List.exists_mem_of_ne_nil _ hlp_ne
      obtain ⟨hx, _, _, _, hfc⟩ := hd_to_H hFL hdF
      rw [hτ_eq_face hFL hdF]
      exact ineq_tau6_tauVEF_std V hlpfan hmain.1 (dInv d) ⟨hx, hfc.trans h6⟩
    hsum_τ_lt :=
      @totalFaceSquanderBound V hfan hc L hL hUniq hfs f hbij hf hdInv_spec hd_to_H hτ_eq_face
        hs0_lo
    hy_bounds := fun u hu => by
      obtain ⟨F, hFL, huF⟩ := az_mem_vertsF_iff.mp hu
      obtain ⟨d, hdF, hd1⟩ := az_listPairs_fst_mem huF
      obtain ⟨hx, _, h1, _, _⟩ := hd_to_H hFL hdF
      have h := (az_ybox6 hlpfan (dartsTl_mem hx)).1
      change 2 ≤ ‖vMap u‖ ∧ ‖vMap u‖ ≤ 2.52
      rw [← hd1, h1]; simpa [y1Fan] using h
    he_sym := fun u v => dist_comm (vMap u) (vMap v)
    he_bounds := fun F hFL d hdF => by
      obtain ⟨hx, _, h1, h2, _⟩ := hd_to_H hFL hdF
      have h := (az_ybox6 hlpfan (dartsTl_mem hx)).2.2.2.2.2
      change 2 ≤ dist (vMap d.1) (vMap d.2) ∧ dist (vMap d.1) (vMap d.2) ≤ 2.52
      rw [h1, h2]; simpa [y6Fan, dist_eq_norm] using h
    ha_tri := fun F hFL h3 d hdF => by
      obtain ⟨hx, _, _, _, hfc⟩ := hd_to_H hFL hdF
      have hfc3 : (H.face (dInv d)).ncard = 3 := hfc.trans h3
      exact ⟨le_of_lt (kcAzimTriLo V hfan hc hlpineq (Or.inr (dartsTl_mem hx)) hfc3),
             le_of_lt (kcAzimTriHi V hfan hc (Or.inr (dartsTl_mem hx)) hfc3)⟩
    ha_nontri := fun F hFL hgt d hdF => by
      obtain ⟨hx, _, _, _, hfc⟩ := hd_to_H hFL hdF
      have hlt : azimDart V (ESTD V) (dInv d) < Real.pi := hfs (dInv d) (Or.inr (dartsTl_mem hx))
      have hpi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
      exact ⟨le_of_lt (kcAzimNontri V hfan hc (Or.inr (dartsTl_mem hx)) (hfc ▸ hgt)), by linarith⟩
    hr_eq := fun _ _ _ _ => rfl
    hτ_eq := fun F hFL =>
      @faceSquanderEqWeightedAzimuthSum V hfan L hL hUniq hlpfan f hbij hf hdInv_spec hd_to_H
        hτ_eq_face hr_eq_lpr F hFL
    hsum_a := fun u hu =>
      @nodeAzimuthSum V hfan L hL hGN hfs f hbij hn hdInv_spec hd_to_H u hu
    hsum_r := fun u hu => by
      have ha_sum :
          (((listOfDarts L).filter (fun d => Nat.beq d.1 u)).map aFn).sum = 2 * Real.pi :=
        @nodeAzimuthSum V hfan L hL hGN hfs f hbij hn hdInv_spec hd_to_H u hu
      have hfac : ∀ (l : List (ℕ × ℕ)), (∀ d ∈ l, d.1 = u) →
          (l.map rFn).sum = (l.map aFn).sum * (1 + (50 / 13 : ℝ) * sol0 / (2 * Real.pi) * (yFn u -
            2)) := by
        intro l; induction l with
        | nil => intros; simp
        | cons d ds ih =>
          intro hl; simp only [List.map_cons, List.sum_cons, ih (fun e he => hl e
            (List.mem_cons_of_mem _ he))]
          change aFn d * (1 + (50 / 13 : ℝ) * sol0 / (2 * Real.pi) * (yFn d.1 - 2)) + _ = _
          rw [hl d List.mem_cons_self]; ring
      rw [hfac _ (fun d hd => Nat.beq_eq.mp (List.mem_filter.mp hd).2)]
      change (((listOfDarts L).filter (fun d => Nat.beq d.1 u)).map aFn).sum * _ = _
      rw [ha_sum]
      have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]
    htri_p1 := fun F hFL h3 d hdF =>
      @triangleAzimuthSquanderLower V hfan hlpineq hmain L hlpfan hfs f hd_to_H hτ_eq_face F hFL
        h3 d hdF
    htri_p2 := fun F hFL h3 d hdF =>
      @triangleAzimuthSquanderUpper V hfan hlpineq hmain L hlpfan hfs f hd_to_H hτ_eq_face F hFL
        h3 d hdF
    htri_p3 := fun F hFL h3 d hdF =>
      @triangleAzimuthSquanderWideUpper V hfan hlpineq hmain L hlpfan hfs f hd_to_H hτ_eq_face F
        hFL h3 d hdF
    htri_112 := fun F hFL h3 j hj =>
      @triangleFaceSquanderBound112 V hfan hlpineq hmain L hlpfan f hτ_eq_face hdart_tri_y F hFL
        h3 j hj
    htri_107 := fun F hFL h3 j hj =>
      @triangleWeightedAzimuthBound107 V hfan hlpineq L hlpfan hfs hsub f hr_eq_lpr hdart_tri_y F
        hFL h3 j hj
    hquad_q3 := fun F hFL h4 d hdF => by
      obtain ⟨hx, _, _, _, hfc⟩ := hd_to_H hFL hdF
      rw [hτ_eq_face hFL hdF]
      exact kcQ3_per_dart V hfan hc hlpineq hmain (dartsTl_mem hx) (hfc.trans h4)
    hquad_q4 := fun F hFL h4 d hdF => by
      obtain ⟨hx, _, _, _, hfc⟩ := hd_to_H hFL hdF
      rw [hτ_eq_face hFL hdF]
      exact kcQ4_per_dart V hfan hc hlpineq hmain (dartsTl_mem hx) (hfc.trans h4)
    hnontri_106 := fun F hFL hgt j hj =>
      @nontriangleAzimuthBound106 V hfan hlpineq L hL hlpfan f hn hvMap_snd hd_to_H
        hnode_eq_of_face F hFL hgt j hj
  }⟩

end Kepler.Text.Tame.Tight
