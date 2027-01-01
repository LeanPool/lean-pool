/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Local.TameLp.ConvexLocalAssembly
public import LeanPool.Kepler.Nli.Certs.Slim.C549Close
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.LpWhalesClose

/-!
  Kepler/Nli/Kc/AzimBridge — lane `kc-geom-bridge-w1` (2026-12-01).

  Geometric bridge from `Contravening V` / `FAN 0 V (ESTD V)` / `azimDart`
  to six-length `dihY` bounds, discharging two atoms of `NliKcblrqcSplit`:
  - `nliKcblrqcAzimTriHi` (`5490182221`, triangular face `azimDart < 1.893`,
    via `C549StmtBridge.c549_bank_bridge_089` + `C549G5.Close.hleaf549`);
  - `nliKcblrqcAzimNontri` (`2570626711`, non-triangular face `1.15 < azimDart`,
    via `C2570626711.bank_bridge_123` + `C2570626711.hleaf257` +
    `PROPERTIES_TRIANGLE_FAN` diagonal exclusion + `dih_y_mono_p22` y4-lifting
    + `C549StmtBridge.deltaX_ge_128` + `DELTA_Y_POS_4POINTS_B`).

  Also exports reusable interfaces `contravening_azimDart_eq_dihY`,
  `contravening_tri_box6`, `contravening_azim_tri_of_dihY_bound`, and
  `kcAzimTriLo_of_lp573` for the remaining `5735387903` atom (`nliKcblrqcAzimTriLo`).

  HOL anchors:
  - `CONTRAVENING_AZIM_DART_EQ_DIH_Y` (`tame/tame_general.hl:439`)
  - `fully_surrounded_diag_not_in_dart` (`formal_lp/hypermap/ssreflect/add_triangle.vhl:527`)
  - `contravening_non_triangular_face_dist` (`tame/ssreflect/tame_lemmas.vhl:752`)
  - `DIH_Y_INEQ` (`tame/Inequalities.hl:658`)

  Trust: zero `axiom` / `sorry` / `admit` / `native_decide`; standard three axioms only.
-/

@[expose] public section

namespace Kepler.Nli.Kc

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ### Section 1. Common geometric bridge (`azimDart = dihY`) -/

private theorem contravening_fullySurrounded (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) :
    FullySurrounded V (ESTD V) :=
  (contravening_lp_fan_of_fan V hfan hc).2.1

private theorem contravening_dart_mem_dart1 (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    {d : V3 × V3} (hd : d ∈ dartOfFan V (ESTD V)) :
    d ∈ dart1OfFan V (ESTD V) := by
  rwa [← yk_dart1_eq hfan (contravening_fullySurrounded V hfan hc)]

private theorem sigma_mem_dart1 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v w : V3} (hd : (v, w) ∈ dart1OfFan V E) :
    (v, sigmaFan 0 V E v w) ∈ dart1OfFan V E := by
  have hmemV := FAN_in_setOfEdge 0 V E v w hfan hd
  have hs : sigmaFan 0 V E v w ∈ setOfEdge v V E :=
    sigma_fan_in_setOfEdge hfan hmemV.2.2.1
  exact (properties_of_setOfEdge_fan 0 V E v (sigmaFan 0 V E v w) hfan).mpr hs

private theorem azimDart_eq_dihV {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E) :
    azimDart V E (v, w) = dihV 0 v w (sigmaFan 0 V E v w) := by
  have hπ : azimDart V E (v, w) < Real.pi := hfs (v, w) (Set.mem_union_right _ hd)
  by_cases hnc : (setOfEdge v V E).ncard > 1
  · have hbr : azimDart V E (v, w) = azim 0 v w (sigmaFan 0 V E v w) := by
      change (if (v : V3) = w then (2 : ℝ) * Real.pi
        else if (setOfEdge v V E).ncard > 1
          then azim 0 v w (sigmaFan 0 V E v w) else 2 * Real.pi)
        = azim 0 v w (sigmaFan 0 V E v w)
      rw [ite_eq_right (edge_ne_of_fan hfan hd), ite_eq_left hnc]
    rw [hbr] at hπ
    have hncol1 : ¬ Collinear3 0 v w := hfan.2.2.2.2.1 {v, w} hd
    have hd' : (v, sigmaFan 0 V E v w) ∈ dart1OfFan V E := sigma_mem_dart1 hfan hd
    have hncol2 : ¬ Collinear3 0 v (sigmaFan 0 V E v w) :=
      hfan.2.2.2.2.1 {v, sigmaFan 0 V E v w} hd'
    rw [hbr, azim_dihv_same hncol1 hncol2 hπ]
  · have h2pi : azimDart V E (v, w) = 2 * Real.pi := by
      change (if (v : V3) = w then (2 : ℝ) * Real.pi
        else if (setOfEdge v V E).ncard > 1
          then azim 0 v w (sigmaFan 0 V E v w) else 2 * Real.pi)
        = (2 : ℝ) * Real.pi
      rw [ite_eq_right (edge_ne_of_fan hfan hd),
        ite_eq_right (by omega : ¬ (setOfEdge v V E).ncard > 1)]
    rw [h2pi] at hπ
    linarith [Real.pi_pos]

/-- HOL `CONTRAVENING_AZIM_DART_EQ_DIH_Y` (`tame/tame_general.hl:439`):
for any dart `(v, w)` of a contravening ESTD fan, `azimDart` equals `dihY`
of the six tetrahedron distances formed by `0, v, w, sigmaFan 0 V (ESTD V) v w`. -/
theorem contravening_azimDart_eq_dihY
    (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    {v w : V3} (hd : (v, w) ∈ dartOfFan V (ESTD V)) :
    azimDart V (ESTD V) (v, w) =
      dihY ‖v‖ ‖w‖ ‖sigmaFan 0 V (ESTD V) v w‖
        (dist w (sigmaFan 0 V (ESTD V) v w))
        (dist v (sigmaFan 0 V (ESTD V) v w))
        (dist v w) := by
  have hfs : FullySurrounded V (ESTD V) := contravening_fullySurrounded V hfan hc
  have hd1 : (v, w) ∈ dart1OfFan V (ESTD V) := contravening_dart_mem_dart1 V hfan hc hd
  have hd2 : (v, sigmaFan 0 V (ESTD V) v w) ∈ dart1OfFan V (ESTD V) :=
    sigma_mem_dart1 hfan hd1
  have hncol1 : ¬ Collinear ℝ ({(0 : V3), v, w} : Set V3) :=
    hfan.2.2.2.2.1 {v, w} hd1
  have hncol2 : ¬ Collinear ℝ ({(0 : V3), v, sigmaFan 0 V (ESTD V) v w} : Set V3) :=
    hfan.2.2.2.2.1 {v, sigmaFan 0 V (ESTD V) v w} hd2
  rw [azimDart_eq_dihV hfan hfs hd1,
    DIHV_EQ_DIH_Y_4PT_B 0 v w (sigmaFan 0 V (ESTD V) v w) hncol1 hncol2]
  simp only [dist_zero_left]

/-! ### Section 2. Length bounds and sigma/faceMap helpers -/

private theorem estd_dist_le {V : Set V3} {a b : V3} (h : {a, b} ∈ ESTD V) :
    dist a b ≤ 2 * h0 := by
  obtain ⟨x, y, he, -, -, -, hle⟩ := h
  rcases Set.pair_eq_pair_iff.mp he with hp | hp
  · rw [hp.1, hp.2]; exact hle
  · rw [hp.1, hp.2, dist_comm]; exact hle

private theorem norm_bounds_252 {V : Set V3} (hc : Contravening V) {v : V3} (hv : v ∈ V) :
    (2.0 : ℝ) ≤ ‖v‖ ∧ ‖v‖ ≤ (2.52 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := yk_norm_v hc.2.1 hv
  have h52 : (2 : ℝ) * h0 = (2.52 : ℝ) := by norm_num [h0]
  exact ⟨by linarith, by linarith⟩

private theorem estd_bounds_252 {V : Set V3} (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) {a b : V3} (hd : (a, b) ∈ dart1OfFan V (ESTD V)) :
    (2.0 : ℝ) ≤ dist a b ∧ dist a b ≤ (2.52 : ℝ) := by
  have hmem := FAN_in_setOfEdge 0 V (ESTD V) a b hfan hd
  have hlo : (2 : ℝ) ≤ dist a b :=
    Kepler.Packing.dist_ge_two hc.1 hmem.1 hmem.2.1 (edge_ne_of_fan hfan hd)
  have hhi : dist a b ≤ 2 * h0 := estd_dist_le hd
  have h52 : (2 : ℝ) * h0 = (2.52 : ℝ) := by norm_num [h0]
  exact ⟨by linarith, by linarith⟩

private theorem inverseSigmaFan_of_sigma {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {b z a : V3}
    (hz : z ∈ setOfEdge b V E) (ha : a ∈ setOfEdge b V E)
    (hσ : sigmaFan 0 V E b z = a) :
    inverseSigmaFan 0 V E b a = z := by
  obtain ⟨hz', hσ'⟩ := inverseSigmaFan_eq hfan ha rfl
  exact mono_sigma_fan hfan hz' hz (hσ'.trans hσ.symm)

private theorem faceMap_of_sigma {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {a b c : V3}
    (hab : (a, b) ∈ dart1OfFan V E) (hbc : (b, c) ∈ dart1OfFan V E)
    (hσ : sigmaFan 0 V E b c = a) :
    (hypermapOfFanTl V E hfan).faceMap (a, b) = (b, c) := by
  rw [faceMapTl_apply hab]
  change (b, inverseSigmaFan 0 V E b a) = (b, c)
  have ha : a ∈ setOfEdge b V E := (FAN_in_setOfEdge 0 V E a b hfan hab).2.2.2
  have hc : c ∈ setOfEdge b V E := (FAN_in_setOfEdge 0 V E b c hfan hbc).2.2.1
  rw [inverseSigmaFan_of_sigma hfan hc ha hσ]

/-! ### Section 3. Triangular face six-length box and reusable interface -/

/-- In a 3-element face of `hypermapOfFanTl`, `(w, sigmaFan 0 V E v w)` is also a dart1 edge. -/
theorem tri_face_sigma_edge {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h3 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3) :
    (w, sigmaFan 0 V E v w) ∈ dart1OfFan V E := by
  set H := hypermapOfFanTl V E hfan
  set u := sigmaFan 0 V E v w
  have hvu : (v, u) ∈ dart1OfFan V E := sigma_mem_dart1 hfan hd
  have huv : (u, v) ∈ dart1OfFan V E := by
    change {u, v} ∈ E
    rw [Set.pair_comm]
    exact hvu
  have hfuv : H.faceMap (u, v) = (v, w) := faceMap_of_sigma hfan huv hd rfl
  have hpow3 : (H.faceMap ^ 3) (v, w) = (v, w) := by
    have hself := H.faceMap_permutes.pow_ncard_orbitMap_apply_self (v, w)
    change (H.faceMap ^ (H.face (v, w)).ncard) (v, w) = (v, w) at hself
    rw [h3] at hself
    exact hself
  have hpow2 : (H.faceMap ^ 2) (v, w) = (u, v) := by
    apply H.faceMap.injective
    calc H.faceMap ((H.faceMap ^ 2) (v, w))
        = (H.faceMap ^ 3) (v, w) := by rw [pow_succ']; rfl
      _ = (v, w) := hpow3
      _ = H.faceMap (u, v) := hfuv.symm
  have hf1 : H.faceMap (v, w) = (w, inverseSigmaFan 0 V E w v) := by
    rw [faceMapTl_apply hd]; rfl
  set z := inverseSigmaFan 0 V E w v
  have hv_soe : v ∈ setOfEdge w V E := (FAN_in_setOfEdge 0 V E v w hfan hd).2.2.2
  have hz_soe : z ∈ setOfEdge w V E := (inverseSigmaFan_eq hfan hv_soe rfl).1
  have hwz : (w, z) ∈ dart1OfFan V E :=
    (properties_of_setOfEdge_fan 0 V E w z hfan).mpr hz_soe
  have hf2 : H.faceMap (w, z) = (z, inverseSigmaFan 0 V E z w) := by
    rw [faceMapTl_apply hwz]; rfl
  have hzu : z = u := by
    have hstep : (H.faceMap ^ 2) (v, w) = (z, inverseSigmaFan 0 V E z w) := by
      calc (H.faceMap ^ 2) (v, w)
          = H.faceMap (H.faceMap (v, w)) := by rw [pow_two]; rfl
        _ = H.faceMap (w, z) := by rw [hf1]
        _ = (z, inverseSigmaFan 0 V E z w) := hf2
    rw [hpow2] at hstep
    exact (Prod.mk.inj hstep).1.symm
  rwa [← hzu]

/-- All six tetrahedron lengths of a triangular face dart lie in `[2.0, 2.52]`. -/
theorem contravening_tri_box6
    (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    {v w : V3} (hd : (v, w) ∈ dartOfFan V (ESTD V))
    (h3 : ((hypermapOfFanTl V (ESTD V) hfan).face (v, w)).ncard = 3) :
    let u := sigmaFan 0 V (ESTD V) v w
    ((2.0 : ℝ) ≤ ‖v‖ ∧ ‖v‖ ≤ (2.52 : ℝ)) ∧
    ((2.0 : ℝ) ≤ ‖w‖ ∧ ‖w‖ ≤ (2.52 : ℝ)) ∧
    ((2.0 : ℝ) ≤ ‖u‖ ∧ ‖u‖ ≤ (2.52 : ℝ)) ∧
    ((2.0 : ℝ) ≤ dist w u ∧ dist w u ≤ (2.52 : ℝ)) ∧
    ((2.0 : ℝ) ≤ dist v u ∧ dist v u ≤ (2.52 : ℝ)) ∧
    ((2.0 : ℝ) ≤ dist v w ∧ dist v w ≤ (2.52 : ℝ)) := by
  have hd1 : (v, w) ∈ dart1OfFan V (ESTD V) := contravening_dart_mem_dart1 V hfan hc hd
  have hvu : (v, sigmaFan 0 V (ESTD V) v w) ∈ dart1OfFan V (ESTD V) :=
    sigma_mem_dart1 hfan hd1
  have hwu : (w, sigmaFan 0 V (ESTD V) v w) ∈ dart1OfFan V (ESTD V) :=
    tri_face_sigma_edge hfan hd1 h3
  have hvwV := yk_in_dart_inV hfan hd1
  have hvuV := yk_in_dart_inV hfan hvu
  exact ⟨norm_bounds_252 hc hvwV.1, norm_bounds_252 hc hvwV.2,
    norm_bounds_252 hc hvuV.2, estd_bounds_252 hfan hc hwu,
    estd_bounds_252 hfan hc hvu, estd_bounds_252 hfan hc hd1⟩

/-- Generic triangular-face bridge: any predicate holding on `dihY` over `[2.0, 2.52]^6`
transfers to `azimDart` on every triangular face of a contravening ESTD fan.
Reusable for both `5490182221` (`TriHi`) and `5735387903` (`TriLo`). -/
theorem contravening_azim_tri_of_dihY_bound
    (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    {y : V3 × V3} (hy : y ∈ dartOfFan V (ESTD V))
    (h3 : ((hypermapOfFanTl V (ESTD V) hfan).face y).ncard = 3)
    {P : ℝ → Prop}
    (hP : ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      ((2.0 : ℝ) ≤ y1 ∧ y1 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y2 ∧ y2 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y3 ∧ y3 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y4 ∧ y4 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y5 ∧ y5 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y6 ∧ y6 ≤ (2.52 : ℝ)) →
      P (dihY y1 y2 y3 y4 y5 y6)) :
    P (azimDart V (ESTD V) y) := by
  rcases y with ⟨v, w⟩
  rw [contravening_azimDart_eq_dihY V hfan hc hy]
  obtain ⟨h1, h2, h3b, h4, h5, h6⟩ := contravening_tri_box6 V hfan hc hy h3
  exact hP _ _ _ _ _ _ h1 h2 h3b h4 h5 h6

/-- Reusable interface for `nliKcblrqcAzimTriLo` (not wired in this lane;
takes any proof of the `5735387903` box inequality `lpIneqStatement_090`). -/
theorem kcAzimTriLo_of_lp573
    (h573 : ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      ((2.0 : ℝ) ≤ y1 ∧ y1 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y2 ∧ y2 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y3 ∧ y3 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y4 ∧ y4 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y5 ∧ y5 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y6 ∧ y6 ≤ (2.52 : ℝ)) →
      ((dihY y1 y2 y3 y4 y5 y6) > (0.852 : ℝ))) :
    ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)) (y : V3 × V3), Contravening V →
      y ∈ dartOfFan V (ESTD V) →
      (((hypermapOfFanTl V (ESTD V) hfan).face y).ncard = 3 →
          (0.852:ℝ) < azimDart V (ESTD V) y) := by
  intro V hfan y hc hy h3
  exact contravening_azim_tri_of_dihY_bound V hfan hc hy h3
    (P := fun t => (0.852 : ℝ) < t) h573

/-! ### Section 4. Discharge of `nliKcblrqcAzimTriHi` (`5490182221`) -/

/-- Discharge of `NliKcblrqcSplit.nliKcblrqcAzimTriHi` via `5490182221`
(`C549StmtBridge.c549_bank_bridge_089` + `C549G5.Close.hleaf549`). -/
theorem kcAzimTriHi :
    ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)) (y : V3 × V3), Contravening V →
      y ∈ dartOfFan V (ESTD V) →
      (((hypermapOfFanTl V (ESTD V) hfan).face y).ncard = 3 →
          azimDart V (ESTD V) y < (1.893:ℝ)) := by
  intro V hfan y hc hy h3
  exact contravening_azim_tri_of_dihY_bound V hfan hc hy h3
    (P := fun t => t < (1.893 : ℝ))
    (Kepler.Nli.Slim.C549Bridge.c549_bank_bridge_089
      Kepler.Nli.Slim.C549Close.hleaf549)

/-! ### Section 5. Non-triangular diagonal exclusion and `y4`-lifting (`2570626711`) -/

private theorem contravening_fan80 (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) :
    Kepler.Text.Fan.fan80 0 V (ESTD V) := by
  have hsurr : ∀ v ∈ V, surroundedNode V (ESTD V) v := hc.2.2.2.2.2.1
  have hcard3 : ∀ v ∈ V, 3 ≤ (setOfEdge v V (ESTD V)).ncard := fun v hv =>
    SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan hv (hsurr v hv)
  intro v u he
  have hvV : v ∈ V := (FAN_in_setOfEdge 0 V (ESTD V) v u hfan he).1
  have hd1 : (v, u) ∈ dart1OfFan V (ESTD V) := he
  have hlt : azimDart V (ESTD V) (v, u) < Real.pi :=
    hsurr v hvV (v, u) (Set.mem_union_right _ hd1) rfl
  have hne : v ≠ u := edge_ne_of_fan hfan he
  have heq : azimDart V (ESTD V) (v, u) = azim 0 v u (sigmaFan 0 V (ESTD V) v u) := by
    change (if (v, u).1 = (v, u).2 then 2 * Real.pi else
      if (setOfEdge (v, u).1 V (ESTD V)).ncard > 1 then
        azim 0 (v, u).1 (v, u).2 (sigmaFan 0 V (ESTD V) (v, u).1 (v, u).2)
      else 2 * Real.pi) = _
    have hgt : (setOfEdge (v, u).1 V (ESTD V)).ncard > 1 :=
      lt_of_lt_of_le (by omega : (1 : ℕ) < 3) (hcard3 v hvV)
    rw [ite_eq_right hne, ite_eq_left hgt]
  rw [heq] at hlt
  refine ⟨?_, hlt⟩
  refine lt_of_le_of_ne (azim_nonneg 0 v u _) ?_
  intro h0
  have hsoene : setOfEdge v V (ESTD V) ≠ {u} := by
    intro h1
    have hge := hcard3 v hvV
    rw [h1, Set.ncard_singleton] at hge
    omega
  have hsig := SIGMA_FAN hsoene hfan
    ((properties_of_setOfEdge_fan 0 V (ESTD V) v u hfan).mp he)
  exact hsig.2.1 (unique_azim0_point_fan hfan he
    ((properties_of_setOfEdge_fan 0 V (ESTD V) v (sigmaFan 0 V (ESTD V) v u) hfan).mpr
      hsig.1)
    h0.symm).symm

/-- HOL `fully_surrounded_diag_not_in_dart` (`add_triangle.vhl:527`):
on a non-triangular face (`3 < face.ncard`) of a contravening ESTD fan,
`u = sigmaFan 0 V (ESTD V) v w` satisfies `w ≠ u` and `{w, u} ∉ ESTD V`. -/
theorem contravening_nontri_diag_not_mem_estd
    (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    {v w : V3} (hd : (v, w) ∈ dartOfFan V (ESTD V))
    (hgt3 : 3 < ((hypermapOfFanTl V (ESTD V) hfan).face (v, w)).ncard) :
    w ≠ sigmaFan 0 V (ESTD V) v w ∧ {w, sigmaFan 0 V (ESTD V) v w} ∉ ESTD V := by
  set E := ESTD V
  set u := sigmaFan 0 V E v w
  have hd1 : (v, w) ∈ dart1OfFan V E := contravening_dart_mem_dart1 V hfan hc hd
  have hsurr : ∀ z ∈ V, surroundedNode V E z := hc.2.2.2.2.2.1
  have hcard3 : ∀ z ∈ V, 3 ≤ (setOfEdge z V E).ncard := fun z hz =>
    SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan hz (hsurr z hz)
  have hcard1 : ∀ z ∈ V, 1 < (setOfEdge z V E).ncard := fun z hz =>
    lt_of_lt_of_le (by omega) (hcard3 z hz)
  have hvV : v ∈ V := (FAN_in_setOfEdge 0 V E v w hfan hd1).1
  have hsoene : setOfEdge v V E ≠ {w} := by
    intro h1
    have hge := hcard3 v hvV
    rw [h1, Set.ncard_singleton] at hge
    omega
  have hsig := SIGMA_FAN hsoene hfan
    ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)
  refine ⟨hsig.2.1.symm, ?_⟩
  intro hwu
  have hvu : (v, u) ∈ dart1OfFan V E :=
    (properties_of_setOfEdge_fan 0 V E v u hfan).mpr hsig.1
  have huv : {u, v} ∈ E := by rw [Set.pair_comm]; exact hvu
  have hvw : {v, w} ∈ E := hd1
  have hfan80 : Kepler.Text.Fan.fan80 0 V E := contravening_fan80 V hfan hc
  obtain ⟨hσ1, hσ2⟩ :=
    PROPERTIES_TRIANGLE_FAN (x := 0) (v := u) (u := v) (w := w)
      hfan huv hvw hwu rfl hcard1 hfan80
  set H := hypermapOfFanTl V E hfan
  have hf1 : H.faceMap (v, w) = (w, u) := faceMap_of_sigma hfan hd1 hwu hσ2
  have hf2 : H.faceMap (w, u) = (u, v) := faceMap_of_sigma hfan hwu huv hσ1
  have hf3 : H.faceMap (u, v) = (v, w) := faceMap_of_sigma hfan huv hd1 rfl
  have hpow3 : (H.faceMap ^ 3) (v, w) = (v, w) := by
    calc (H.faceMap ^ 3) (v, w)
        = H.faceMap ((H.faceMap ^ 2) (v, w)) := by rw [pow_succ']; rfl
      _ = H.faceMap (H.faceMap (H.faceMap (v, w))) := by rw [pow_two]; rfl
      _ = (v, w) := by rw [hf1, hf2, hf3]
  have hle3 : (H.face (v, w)).ncard ≤ 3 :=
    card_orbit_le H.faceMap (by norm_num) hpow3
  omega

/-- HOL `contravening_non_triangular_face_dist` (`tame_lemmas.vhl:752`):
on a non-triangular face, the five ESTD/norm lengths lie in `[2.0, 2*h0]`
and the opposite diagonal satisfies `2*h0 ≤ dist w u`. -/
theorem contravening_nontri_box6
    (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    {v w : V3} (hd : (v, w) ∈ dartOfFan V (ESTD V))
    (hgt3 : 3 < ((hypermapOfFanTl V (ESTD V) hfan).face (v, w)).ncard) :
    let u := sigmaFan 0 V (ESTD V) v w
    ((2.0 : ℝ) ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * h0) ∧
    ((2.0 : ℝ) ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * h0) ∧
    ((2.0 : ℝ) ≤ ‖u‖ ∧ ‖u‖ ≤ 2 * h0) ∧
    (2 * h0 ≤ dist w u) ∧
    ((2.0 : ℝ) ≤ dist v u ∧ dist v u ≤ 2 * h0) ∧
    ((2.0 : ℝ) ≤ dist v w ∧ dist v w ≤ 2 * h0) := by
  have hlpfan : LpFan V (ESTD V) := contravening_lp_fan_of_fan V hfan hc
  have hd1 : (v, w) ∈ dart1OfFan V (ESTD V) := contravening_dart_mem_dart1 V hfan hc hd
  have hvu : (v, sigmaFan 0 V (ESTD V) v w) ∈ dart1OfFan V (ESTD V) :=
    sigma_mem_dart1 hfan hd1
  have hvwV := yk_in_dart_inV hfan hd1
  have hvuV := yk_in_dart_inV hfan hvu
  obtain ⟨hne_wu, hnot_wu⟩ := contravening_nontri_diag_not_mem_estd V hfan hc hd hgt3
  have h52 : (2 : ℝ) * h0 = (2.52 : ℝ) := by norm_num [h0]
  have hwu_ge : 2 * h0 ≤ dist w (sigmaFan 0 V (ESTD V) v w) := by
    have hge := hlpfan.2.2.1 w (sigmaFan 0 V (ESTD V) v w) hvwV.2 hvuV.2 hne_wu hnot_wu
    linarith
  have hvB := norm_bounds_252 hc hvwV.1
  have hwB := norm_bounds_252 hc hvwV.2
  have huB := norm_bounds_252 hc hvuV.2
  have hvuB := estd_bounds_252 hfan hc hvu
  have hvwB := estd_bounds_252 hfan hc hd1
  exact ⟨⟨hvB.1, by linarith [hvB.2]⟩, ⟨hwB.1, by linarith [hwB.2]⟩,
    ⟨huB.1, by linarith [huB.2]⟩, hwu_ge,
    ⟨hvuB.1, by linarith [hvuB.2]⟩, ⟨hvwB.1, by linarith [hvwB.2]⟩⟩

private theorem sq_bounds_4_63504 {y : ℝ} (hlo : (2.0 : ℝ) ≤ y) (hhi : y ≤ 2 * h0) :
    (4 : ℝ) ≤ y * y ∧ y * y ≤ (6.3504 : ℝ) := by
  have h52 : (2 : ℝ) * h0 = (2.52 : ℝ) := by norm_num [h0]
  have hlo2 : (2 : ℝ) ≤ y := by linarith
  have hhi2 : y ≤ (2.52 : ℝ) := by linarith
  refine ⟨by nlinarith, ?_⟩
  have hp : 0 ≤ y * ((2.52 : ℝ) - y) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Discharge of `NliKcblrqcSplit.nliKcblrqcAzimNontri` via `2570626711`
(`C2570626711.bank_bridge_123` + `C2570626711.hleaf257`), lifted from pinned
`y4 = 2 * h0` to `y4 = dist w u ≥ 2 * h0` by `dih_y_mono_p22` over
`C549StmtBridge.deltaX_ge_128` and `DELTA_Y_POS_4POINTS_B`. -/
theorem kcAzimNontri :
    ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)) (y : V3 × V3), Contravening V →
      y ∈ dartOfFan V (ESTD V) →
      (3 < ((hypermapOfFanTl V (ESTD V) hfan).face y).ncard →
          (1.15:ℝ) < azimDart V (ESTD V) y) := by
  intro V hfan y hc hy hgt3
  rcases y with ⟨v, w⟩
  rw [contravening_azimDart_eq_dihY V hfan hc hy]
  set u := sigmaFan 0 V (ESTD V) v w
  obtain ⟨h1, h2, h3, h4ge, h5, h6⟩ := contravening_nontri_box6 V hfan hc hy hgt3
  -- Step 1: pinned y4 = 2 * h0 bound from certified 2570626711
  have hbase : (1.15 : ℝ) < dihY ‖v‖ ‖w‖ ‖u‖ (2 * h0) (dist v u) (dist v w) :=
    Kepler.Nli.Tier1Diet.LpWhalesClose.LP2570626711_proved
      ‖v‖ ‖w‖ ‖u‖ (2 * h0) (dist v u) (dist v w)
      h1 h2 h3 ⟨le_refl _, le_refl _⟩ h5 h6
  -- Step 2: 0 < deltaY at pinned y4 = 2 * h0 (via deltaX_ge_128 on [4, 6.3504]^6)
  have h52 : (2 : ℝ) * h0 = (2.52 : ℝ) := by norm_num [h0]
  have hx1 := sq_bounds_4_63504 h1.1 h1.2
  have hx2 := sq_bounds_4_63504 h2.1 h2.2
  have hx3 := sq_bounds_4_63504 h3.1 h3.2
  have hx4 : (4 : ℝ) ≤ (2 * h0) * (2 * h0) ∧ (2 * h0) * (2 * h0) ≤ (6.3504 : ℝ) := by
    rw [h52]; norm_num
  have hx5 := sq_bounds_4_63504 h5.1 h5.2
  have hx6 := sq_bounds_4_63504 h6.1 h6.2
  have hdx : (128 : ℝ) ≤
      deltaX (‖v‖ * ‖v‖) (‖w‖ * ‖w‖) (‖u‖ * ‖u‖)
        ((2 * h0) * (2 * h0)) (dist v u * dist v u) (dist v w * dist v w) :=
    Kepler.Nli.Slim.C549Bridge.deltaX_ge_128
      _ _ _ _ _ _ hx1.1 hx1.2 hx2.1 hx2.2 hx3.1 hx3.2 hx4.1 hx4.2 hx5.1 hx5.2 hx6.1 hx6.2
  have hdy_pos : 0 < deltaY ‖v‖ ‖w‖ ‖u‖ (2 * h0) (dist v u) (dist v w) := by
    change 0 < deltaX (‖v‖ * ‖v‖) (‖w‖ * ‖w‖) (‖u‖ * ‖u‖)
      ((2 * h0) * (2 * h0)) (dist v u * dist v u) (dist v w * dist v w)
    linarith
  -- Step 3: 0 ≤ deltaY at actual y4' = dist w u (Cayley-Menger on 4 points 0, v, w, u)
  have hdy_nn : 0 ≤ deltaY ‖v‖ ‖w‖ ‖u‖ (dist w u) (dist v u) (dist v w) := by
    have hcm := DELTA_Y_POS_4POINTS_B (0 : V3) v w u
    simpa only [dist_zero_left] using hcm
  -- Step 4: lift via dih_y_mono_p22
  have hmono : dihY ‖v‖ ‖w‖ ‖u‖ (2 * h0) (dist v u) (dist v w) ≤
      dihY ‖v‖ ‖w‖ ‖u‖ (dist w u) (dist v u) (dist v w) :=
    dih_y_mono_p22 ‖v‖ ‖w‖ ‖u‖ (2 * h0) (dist v u) (dist v w) (dist w u)
      h4ge (by linarith [h1.1]) (by linarith [h52]) hdy_pos hdy_nn
  linarith

end Kepler.Nli.Kc
