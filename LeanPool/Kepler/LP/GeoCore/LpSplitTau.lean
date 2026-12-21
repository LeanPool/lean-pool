/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.GeoCore.LpSplitTransport
public import LeanPool.Kepler.LP.GeoCore.LpGeoD1Assembly
public import LeanPool.Kepler.LP.GeoCore.LpGeoYBridge
public import LeanPool.Kepler.LP.GeoCore.LpGeoQuadAtoms
public import LeanPool.Kepler.LP.StaticBridge.LpIneqProps

/-!
# Lp Split Tau

Kepler.Text.LP.GeoCore.LpSplitTau — `lp_tau` transport across face splits
  (exact Lean mirrors of HOL `lp_tau_split4`, `lp_tau_split4_extra`,
  `lp_tau_split5_two_diags`, and `lp_tau_split5_one_diag`),
  lane `hlp-h2a-split-transport-w1`, 2026-12-10 (PURE ADDITION).

  Main results:
  * `LpTau V E hfan` — `∀ f ∈ (hypermapOfFanTl V E hfan).faceSet, 0 ≤ tauVEF_p2 V E f`.
  * `lpTau_of_root` — root discharge at `E = ESTD V` from `OrbitSums.lp_tau_estd`.
  * `taum_nonneg_of_apex_flat` (`hlpineq "6988401556"`),
    `taum_nonneg_of_apex_sup_flat` (`hlpineq "1642527039"`),
    `taum_nonneg_of_apex_A` (`hlpineq "8082208587"`).
  * `ys_split_tri1` / `ys_split_tri2` — exact edge/node values of the two new
    split faces in `addDiag V E (v, w)`.
  * `lpTau_split4` — exact HOL `lp_tau_split4` (`lp_main_estimate.vhl:1650`):
    unconditional `LpTau` transport across EVERY quad split (`y4' ≤ 3`).
  * `lpTau_split4_extra` — exact HOL `lp_tau_split4_extra` (`lp_main_estimate.vhl:1414`):
    `LpTau` transport for a 4-face with one exceptional edge `y6 ∈ [2.52, √8]`
    and diagonal `y4' ≤ √8` (the second cut of a pent 2-diag split).
  * `lpTau_split5_one_diag_tri` / `lpTau_split5_one_diag_of_quad_tau` —
    triangle `tauVEF > 0.103` + clean quad-pro face discharge for pent 1-diag splits.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Text.LP.GeoCore.SplitTau

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs lpIneqProp idsLpIneqs listOfDarts findFaceDarts)
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.Bridge
open Kepler.Text.LP.GeoCore.OrbitSums
open Kepler.Text.LP.GeoCore.Quad
open Kepler.Text.LP.GeoCore.SplitFan
open Kepler.Text.LP.GeoCore.SplitTransport

/-! ## §1 `LpTau` predicate & root discharge -/

/-- HOL `lp_tau (V, E)`: every face of the fan hypermap has `0 ≤ tauVEF`. -/
def LpTau (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E) : Prop :=
  ∀ f ∈ (hypermapOfFanTl V E hfan).faceSet, 0 ≤ tauVEF_p2 V E f

/-- Root `LpTau` at `E = ESTD V` from `Contravening V` and `lp_main_estimate`. -/
theorem lpTau_of_root {V : Set V3} {hfan : FAN 0 V (ESTD V)}
    (hlpfan : LpFan V (ESTD V)) (hc : Kepler.Assembly.Contravening V)
    (hmain : lp_main_estimate) :
    LpTau V (ESTD V) hfan :=
  lp_tau_estd hlpfan hc hmain

/-! ## §2 Numeric `taum ≥ 0` helpers from `LpIneqs` -/

private theorem lpIneq_of_id (hlpineq : LpIneqs) (id : String)
    (hid : id ∈ idsLpIneqs) : lpIneqProp id :=
  hlpineq id hid

/-- `taum` swap `(1 3)(4 6)`: `taum y1 y2 y3 y4 y5 y6 = taum y3 y2 y1 y6 y5 y4`. -/
theorem taum_swap13 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 = taum y3 y2 y1 y6 y5 y4 := by
  have h1 := (taum_sym2 y1 y2 y3 y4 y5 y6).2
  have h2 := (taum_sym2 y1 y3 y2 y4 y6 y5).1
  have h3 := (taum_sym2 y3 y1 y2 y6 y4 y5).2
  exact h1.trans (h2.trans h3)

/-- `2.82 < sqrt8` (elementary bound for `apex_sup_flat`). -/
theorem two_eight_two_lt_sqrt8 : (2.82 : ℝ) < sqrt8 := by
  unfold sqrt8
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

/-- `0 ≤ taum` on `apex_flat` box (`[2, 2.52]^3 × [2.52, √8] × [2, 2.52]^2`),
from `hlpineq "6988401556"` (`lpIneqStatement_076`). -/
theorem taum_nonneg_of_apex_flat (hlpineq : LpIneqs)
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : 2.52 ≤ y4 ∧ y4 ≤ sqrt8) (h5 : 2 ≤ y5 ∧ y5 ≤ 2.52) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.52) :
    0 ≤ taum y1 y2 y3 y4 y5 y6 := by
  have hst : Kepler.Assembly.lpIneqStatement_076 :=
    lpIneq_of_id hlpineq "6988401556" (by decide)
  have hgt := hst y1 y2 y3 y4 y5 y6
    ⟨by linarith [h1.1], by linarith [h1.2]⟩
    ⟨by linarith [h2.1], by linarith [h2.2]⟩
    ⟨by linarith [h3.1], by linarith [h3.2]⟩
    ⟨by linarith [h4.1], h4.2⟩
    ⟨by linarith [h5.1], by linarith [h5.2]⟩
    ⟨by linarith [h6.1], by linarith [h6.2]⟩
  linarith

/-- `0 ≤ taum` on `apex_sup_flat` box (`[2, 2.52]^3 × [√8, 3] × [2, 2.52]^2`),
from `hlpineq "1642527039"` (`lpIneqStatement_059`). -/
theorem taum_nonneg_of_apex_sup_flat (hlpineq : LpIneqs)
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : sqrt8 ≤ y4 ∧ y4 ≤ 3) (h5 : 2 ≤ y5 ∧ y5 ≤ 2.52) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.52) :
    0 ≤ taum y1 y2 y3 y4 y5 y6 := by
  have hst : Kepler.Assembly.lpIneqStatement_059 :=
    lpIneq_of_id hlpineq "1642527039" (by decide)
  have hgt := hst y1 y2 y3 y4 y5 y6
    ⟨by linarith [h1.1], by linarith [h1.2]⟩
    ⟨by linarith [h2.1], by linarith [h2.2]⟩
    ⟨by linarith [h3.1], by linarith [h3.2]⟩
    ⟨h4.1, by linarith [h4.2]⟩
    ⟨by linarith [h5.1], by linarith [h5.2]⟩
    ⟨by linarith [h6.1], by linarith [h6.2]⟩
  have hs8 := two_eight_two_lt_sqrt8
  linarith

/-- `0 ≤ taum` on `apex_A` box (`[2, 2.52]^4 × [2.52, √8]^2`),
from `hlpineq "8082208587"` (`lpIneqStatement_069`). -/
theorem taum_nonneg_of_apex_A (hlpineq : LpIneqs)
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 2.52) (h5 : 2.52 ≤ y5 ∧ y5 ≤ sqrt8) (h6 : 2.52 ≤ y6 ∧ y6 ≤ sqrt8) :
    0 ≤ taum y1 y2 y3 y4 y5 y6 := by
  have hst : Kepler.Assembly.lpIneqStatement_069 :=
    lpIneq_of_id hlpineq "8082208587" (by decide)
  have hgt := hst y1 y2 y3 y4 y5 y6
    ⟨by linarith [h1.1], by linarith [h1.2]⟩
    ⟨by linarith [h2.1], by linarith [h2.2]⟩
    ⟨by linarith [h3.1], by linarith [h3.2]⟩
    ⟨by linarith [h4.1], by linarith [h4.2]⟩
    ⟨by linarith [h5.1], h5.2⟩
    ⟨by linarith [h6.1], h6.2⟩
  linarith

/-! ## §3 Split-fan `y`-value identities on the two new faces -/

/-- `sigmaFan` at `(v, w)` is unchanged in `splitFanEdge V E v w` when `face (v,w)` has `> 3` darts.
-/
theorem sigmaFan_split_vw {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard) :
    sigmaFan 0 V (splitFanEdge V E v w) v w = sigmaFan 0 V E v w := by
  have hd_fan : (v, w) ∈ dartOfFan V E := Or.inr hd
  have hsplit := fan_split_fan_face hfan hfs hd_fan
  have hexpl := face_split_fan_face_explicit hfan hfs hd_fan hsplit.1 h3
  have hn := n_split_fan_face hfan hfs hd_fan h3
  dsimp only at hexpl hn
  have hv_ne_w : v ≠ w := hexpl.2.2.2.2.2.2.2.2.1
  have hv_ne_w1 : v ≠ sigmaFan 0 V E v w := hexpl.2.2.2.2.2.2.2.2.2
  have hvw_mem2 : (v, w) ∈ dartOfFan V (splitFanEdge V E v w) :=
    Or.inr (dart1_subset_splitFanEdge v w hd)
  have hne1 : (v, w) ≠ (sigmaFan 0 V E v w, w) := fun h => hv_ne_w1 (congrArg Prod.fst h)
  have hne2 : (v, w) ≠ (sigmaFan 0 V E v w, v) := fun h => hv_ne_w1 (congrArg Prod.fst h)
  have hne3 : (v, w) ≠ fFanPair 0 V E (v, w) := fun h => hv_ne_w (congrArg Prod.fst h)
  have hne4 : (v, w) ≠ (w, sigmaFan 0 V E v w) := fun h => hv_ne_w (congrArg Prod.fst h)
  have h := hn.2.2.2.2 (v, w) hvw_mem2 hne1 hne2 hne3 hne4
  exact congrArg Prod.snd h

/-- `sigmaFan` at `(w1, w)` in `splitFanEdge V E v w` equals `sigmaFan 0 V E w1 v`. -/
theorem sigmaFan_split_w1w {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard) :
    let w1 := sigmaFan 0 V E v w
    sigmaFan 0 V (splitFanEdge V E v w) w1 w = sigmaFan 0 V E w1 v := by
  intro w1
  have hn := n_split_fan_face hfan hfs (Or.inr hd) h3
  exact congrArg Prod.snd hn.1

/-- On a 4-face (or any `> 3`-face) under `LpFan V E`, the diagonal `y4pFan V E (v, w) ≥ 2.52`. -/
theorem y4pFan_ge_252_of_lpFan {V : Set V3} {E : Set (Set V3)} (hlpfan : LpFan V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h3 : 3 < ((hypermapOfFanTl V E hlpfan.1).face (v, w)).ncard) :
    (2.52 : ℝ) ≤ y4pFan V E (v, w) := by
  set w1 := sigmaFan 0 V E v w with hw1
  have hd_fan : (v, w) ∈ dartOfFan V E := Or.inr hd
  have hnot : (w, w1) ∉ dartOfFan V E :=
    fs_diag_not_in_dart hlpfan.1 hlpfan.2.1 hd_fan h3
  have hnotE : ({w, w1} : Set V3) ∉ E := fun h => hnot (Or.inr h)
  have hsplit := fan_split_fan_face hlpfan.1 hlpfan.2.1 hd_fan
  have hexpl := face_split_fan_face_explicit hlpfan.1 hlpfan.2.1 hd_fan hsplit.1 h3
  have hw_ne_w1 : w ≠ w1 := hexpl.2.2.2.2.2.2.2.1.symm
  have hwV : w ∈ V := (FAN_in_setOfEdge 0 V E v w hlpfan.1 hd).2.1
  have hvw1E : ({v, w1} : Set V3) ∈ E :=
    (properties_of_setOfEdge_fan 0 V E v w1 hlpfan.1).mpr
      (sigma_fan_in_setOfEdge hlpfan.1 ((properties_of_setOfEdge_fan 0 V E v w hlpfan.1).mp hd))
  have hw1V : w1 ∈ V := (FAN_in_setOfEdge 0 V E v w1 hlpfan.1 hvw1E).2.1
  have hdist : (2.52 : ℝ) ≤ dist w w1 := hlpfan.2.2.1 w w1 hwV hw1V hw_ne_w1 hnotE
  have hy4 : y4pFan V E (v, w) = dist w w1 := (ys_eq_alt hlpfan.1 hd).2.2.2.1
  linarith

private theorem face_ncard_congr_E {V : Set V3} {E₁ E₂ : Set (Set V3)} (hE : E₁ = E₂)
    (h1 : FAN 0 V E₁) (h2 : FAN 0 V E₂) (x : V3 × V3) :
    ((hypermapOfFanTl V E₁ h1).face x).ncard = ((hypermapOfFanTl V E₂ h2).face x).ncard := by
  subst hE; rfl

/-! ## §4 `lpTau_split4` & `lpTau_split4_extra` (HOL `lp_main_estimate.vhl:1414, 1650`) -/

private theorem two_mul_h0 : (2 : ℝ) * h0 = 2.52 := by
  unfold h0; norm_num

/-- **HOL `lp_tau_split4` (`lp_main_estimate.vhl:1650`)**:
Splitting a 4-face along dart `d` with standard edges `y5, y6, y8, y9 ≤ 2.52`
and diagonal `y4' ≤ 3` preserves `LpTau` unconditionally! -/
theorem lpTau_split4 {V : Set V3} {E : Set (Set V3)} (hlpfan : LpFan V E)
    (htau : LpTau V E hlpfan.1) (hlpineq : LpIneqs)
    {d : V3 × V3} (hd4 : d ∈ dartsK 4 (hypermapOfFanTl V E hlpfan.1))
    (hfan2 : FAN 0 V (addDiag V E d))
    (hb5 : y5Fan V E d ≤ 2.52) (hb6 : y6Fan d ≤ 2.52)
    (hb8 : y8Fan V E d ≤ 2.52) (hb9 : y9Fan V E d ≤ 2.52)
    (hy4 : y4pFan V E d ≤ 3) :
    LpTau V (addDiag V E d) hfan2 := by
  rcases d with ⟨v, w⟩
  have hfan := hlpfan.1
  have hfs := hlpfan.2.1
  have hsub := hlpfan.2.2.2.1
  have hpack := hlpfan.2.2.2.2
  have hd1 : (v, w) ∈ dart1OfFan V E := dartsTl_mem hd4.1
  have hd_fan : (v, w) ∈ dartOfFan V E := Or.inr hd1
  have h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4 := hd4.2
  have h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard := by omega
  have hadd : addDiag V E (v, w) = splitFanEdge V E v w := by
    rw [addDiag_of_mem hd1]; rfl
  have hsplit := fan_split_fan_face hfan hfs hd_fan
  have hfs2 : FullySurrounded V (addDiag V E (v, w)) := by rw [hadd]; exact hsplit.2.2
  set w1 := sigmaFan 0 V E v w with hw1_def
  -- Quad cycle for `y8`/`y9` identification on triangle 2
  obtain ⟨-, hwu1, huw'1, hw'v1, hσvw, hσw'v, hf1, -, -, -⟩ :=
    fan4_cycle (v := v) (w := w) hfan hd1 h4
  set u : V3 := inverse1SigmaFan 0 V E w v with hu_def
  set w' : V3 := inverse1SigmaFan 0 V E u w with hw'_def
  have hw1_eq_w' : w1 = w' := by rw [hw1_def, hw'_def]; exact hσvw
  have hσw1v : sigmaFan 0 V E w1 v = u := by rw [hw1_eq_w', hu_def]; exact hσw'v
  have hy4_lo : (2.52 : ℝ) ≤ y4pFan V E (v, w) := y4pFan_ge_252_of_lpFan hlpfan hd1 h3
  have hy4_dist : y4pFan V E (v, w) = dist w w1 := (ys_eq_alt hfan hd1).2.2.2.1
  have hy5_dist : y5Fan V E (v, w) = dist v w1 := (ys_eq_alt hfan hd1).2.2.2.2.1
  have hy6_dist : y6Fan (v, w) = dist v w := rfl
  have hinv_d : Function.invFun (fFanPairExt 0 V E) (v, w) = (w1, v) := by
    rw [yk_invFunFFanPairExt_apply hfan (v, w), ite_eq_left hd1]
  have hy8_dist : y8Fan V E (v, w) = dist w1 u := by
    change y5Fan V E (Function.invFun (fFanPairExt 0 V E) (v, w)) = dist w1 u
    rw [hinv_d]
    have hw1v1 : (w1, v) ∈ dart1OfFan V E := by rw [hw1_eq_w']; exact hw'v1
    have h := (ys_eq_alt hfan hw1v1).2.2.2.2.1
    rw [hσw1v] at h; exact h
  have hy9_dist : y9Fan V E (v, w) = dist w u := by
    change dist (fFanPairExt 0 V E (v, w)).1 (fFanPairExt 0 V E (v, w)).2 = dist w u
    rw [hf1]
  -- Vertex norm bounds `[2, 2.52]`
  have hvw1E : ({v, w1} : Set V3) ∈ E :=
    (properties_of_setOfEdge_fan 0 V E v w1 hfan).mpr
      (sigma_fan_in_setOfEdge hfan ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1))
  have hv_bnd : 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2.52 := by
    have h := yk_norm_v hsub (FAN_in_setOfEdge 0 V E v w hfan hd1).1
    exact ⟨h.1, h.2.trans_eq two_mul_h0⟩
  have hw_bnd : 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2.52 := by
    have h := yk_norm_v hsub (FAN_in_setOfEdge 0 V E v w hfan hd1).2.1
    exact ⟨h.1, h.2.trans_eq two_mul_h0⟩
  have hw1_bnd : 2 ≤ ‖w1‖ ∧ ‖w1‖ ≤ 2.52 := by
    have h := yk_norm_v hsub (FAN_in_setOfEdge 0 V E v w1 hfan hvw1E).2.1
    exact ⟨h.1, h.2.trans_eq two_mul_h0⟩
  have hu_bnd : 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 2.52 := by
    have h := yk_norm_v hsub (FAN_in_setOfEdge 0 V E w u hfan hwu1).2.1
    exact ⟨h.1, h.2.trans_eq two_mul_h0⟩
  -- Edge lower bounds `≥ 2` from Packing
  have h5_lo : 2 ≤ dist v w1 := by rw [← hy5_dist]; exact y5_lo hfan hpack hd1
  have h6_lo : 2 ≤ dist v w := by rw [← hy6_dist]; exact y6_lo hfan hpack hd1
  have h8_lo : 2 ≤ dist w1 u := by
    rw [← hy8_dist]
    change 2 ≤ y5Fan V E (Function.invFun (fFanPairExt 0 V E) (v, w))
    rw [hinv_d]; exact y5_lo hfan hpack (by rw [hw1_eq_w']; exact hw'v1)
  have h9_lo : 2 ≤ dist w u := by
    have h := y6_lo hfan hpack hwu1; exact h
  have h4_lo' : (2.52 : ℝ) ≤ dist w w1 := by rwa [← hy4_dist]
  have h4_hi' : dist w w1 ≤ 3 := by rwa [← hy4_dist]
  have h5_hi' : dist v w1 ≤ 2.52 := by rwa [← hy5_dist]
  have h6_hi' : dist v w ≤ 2.52 := by rwa [← hy6_dist]
  have h8_hi' : dist w1 u ≤ 2.52 := by rwa [← hy8_dist]
  have h9_hi' : dist w u ≤ 2.52 := by rwa [← hy9_dist]
  -- Classify `f ∈ faceSet(E2)` via `faces_addDiag`
  intro f hf
  have hfaces := faces_addDiag hfan hfs hd_fan hfan2
  dsimp only at hfaces
  rw [hfaces] at hf
  rcases hf with rfl | rfl | ⟨hf_old, hf_ne⟩
  · -- Face 1: `H2.face (v, w)` (3-face)
    have hfan2' : FAN 0 V (splitFanEdge V E v w) := hsplit.1
    have hexpl := face_split_fan_face_explicit hfan hfs hd_fan hfan2' h3
    have hcard1 : ((hypermapOfFanTl V (addDiag V E (v, w)) hfan2).face (v, w)).ncard = 3 :=
      (face_ncard_congr_E hadd hfan2 hfan2' (v, w)).trans hexpl.2.2.1
    have hvw2 : (v, w) ∈ dart1OfFan V (addDiag V E (v, w)) := by
      rw [hadd]; exact dart1_subset_splitFanEdge v w hd1
    have htaum := dart3_tauVEF_eq_taum hfan2 hfs2 hsub ⟨mem_dartsTl hvw2, hcard1⟩
    rw [htaum]
    have hσ1 : sigmaFan 0 V (addDiag V E (v, w)) v w = w1 := by
      rw [hadd]; exact sigmaFan_split_vw hfan hfs hd1 h3
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hfan2 hvw2
    rw [e1, e2, e3, e4, e5, e6, hσ1]
    rcases le_total (dist w w1) sqrt8 with hle8 | hge8
    · exact taum_nonneg_of_apex_flat hlpineq hv_bnd hw_bnd hw1_bnd
        ⟨h4_lo', hle8⟩ ⟨h5_lo, h5_hi'⟩ ⟨h6_lo, h6_hi'⟩
    · exact taum_nonneg_of_apex_sup_flat hlpineq hv_bnd hw_bnd hw1_bnd
        ⟨hge8, h4_hi'⟩ ⟨h5_lo, h5_hi'⟩ ⟨h6_lo, h6_hi'⟩
  · -- Face 2: `H2.face (w1, w)` (3-face)
    have hfan2' : FAN 0 V (splitFanEdge V E v w) := hsplit.1
    have hexpl := face_split_fan_face_explicit hfan hfs hd_fan hfan2' h3
    have hcard2 : ((hypermapOfFanTl V (addDiag V E (v, w)) hfan2).face (w1, w)).ncard = 3 := by
      have hc := hexpl.2.2.2.1
      rw [h4] at hc
      exact (face_ncard_congr_E hadd hfan2 hfan2' (w1, w)).trans hc
    have hw1w2 : (w1, w) ∈ dart1OfFan V (addDiag V E (v, w)) := by
      rw [hadd]; change ({w1, w} : Set V3) ∈ splitFanEdge V E v w
      rw [Set.pair_comm]; exact Set.mem_insert _ _
    have htaum := dart3_tauVEF_eq_taum hfan2 hfs2 hsub ⟨mem_dartsTl hw1w2, hcard2⟩
    rw [htaum]
    have hσ2 : sigmaFan 0 V (addDiag V E (v, w)) w1 w = u := by
      rw [hadd, sigmaFan_split_w1w hfan hfs hd1 h3, hσw1v]
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hfan2 hw1w2
    rw [e1, e2, e3, e4, e5, e6, hσ2, dist_comm w1 w, taum_swap13]
    rcases le_total (dist w w1) sqrt8 with hle8 | hge8
    · exact taum_nonneg_of_apex_flat hlpineq hu_bnd hw_bnd hw1_bnd
        ⟨h4_lo', hle8⟩ ⟨h8_lo, h8_hi'⟩ ⟨h9_lo, h9_hi'⟩
    · exact taum_nonneg_of_apex_sup_flat hlpineq hu_bnd hw_bnd hw1_bnd
        ⟨hge8, h4_hi'⟩ ⟨h8_lo, h8_hi'⟩ ⟨h9_lo, h9_hi'⟩
  · -- Untouched old face: `tauVEF` unchanged!
    rw [hadd, tau_split_fan_face_eq hfan hfs hd_fan hf_old hf_ne]
    exact htau f hf_old

/-- **HOL `lp_tau_split4_extra` (`lp_main_estimate.vhl:1414`)**:
Splitting a 4-face with one exceptional edge `y6 ∈ [2.52, √8]` and diagonal
`y4' ≤ √8` (the second step of a pentagon 2-diagonal split) preserves `LpTau`! -/
theorem lpTau_split4_extra {V : Set V3} {E : Set (Set V3)} (hlpfan : LpFan V E)
    (htau : LpTau V E hlpfan.1) (hlpineq : LpIneqs)
    {d : V3 × V3} (hd4 : d ∈ dartsK 4 (hypermapOfFanTl V E hlpfan.1))
    (hfan2 : FAN 0 V (addDiag V E d))
    (hb5 : y5Fan V E d ≤ 2.52)
    (hb6 : 2.52 ≤ y6Fan d ∧ y6Fan d ≤ sqrt8)
    (hb8 : y8Fan V E d ≤ 2.52) (hb9 : y9Fan V E d ≤ 2.52)
    (hy4 : y4pFan V E d ≤ sqrt8) :
    LpTau V (addDiag V E d) hfan2 := by
  rcases d with ⟨v, w⟩
  have hfan := hlpfan.1
  have hfs := hlpfan.2.1
  have hsub := hlpfan.2.2.2.1
  have hpack := hlpfan.2.2.2.2
  have hd1 : (v, w) ∈ dart1OfFan V E := dartsTl_mem hd4.1
  have hd_fan : (v, w) ∈ dartOfFan V E := Or.inr hd1
  have h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4 := hd4.2
  have h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard := by omega
  have hadd : addDiag V E (v, w) = splitFanEdge V E v w := by
    rw [addDiag_of_mem hd1]; rfl
  have hsplit := fan_split_fan_face hfan hfs hd_fan
  have hfs2 : FullySurrounded V (addDiag V E (v, w)) := by rw [hadd]; exact hsplit.2.2
  set w1 := sigmaFan 0 V E v w with hw1_def
  obtain ⟨-, hwu1, -, hw'v1, hσvw, hσw'v, hf1, -, -, -⟩ :=
    fan4_cycle (v := v) (w := w) hfan hd1 h4
  set u : V3 := inverse1SigmaFan 0 V E w v with hu_def
  set w' : V3 := inverse1SigmaFan 0 V E u w with hw'_def
  have hw1_eq_w' : w1 = w' := by rw [hw1_def, hw'_def]; exact hσvw
  have hσw1v : sigmaFan 0 V E w1 v = u := by rw [hw1_eq_w', hu_def]; exact hσw'v
  have hy4_lo : (2.52 : ℝ) ≤ y4pFan V E (v, w) := y4pFan_ge_252_of_lpFan hlpfan hd1 h3
  have hy4_dist : y4pFan V E (v, w) = dist w w1 := (ys_eq_alt hfan hd1).2.2.2.1
  have hy5_dist : y5Fan V E (v, w) = dist v w1 := (ys_eq_alt hfan hd1).2.2.2.2.1
  have hy6_dist : y6Fan (v, w) = dist v w := rfl
  have hinv_d : Function.invFun (fFanPairExt 0 V E) (v, w) = (w1, v) := by
    rw [yk_invFunFFanPairExt_apply hfan (v, w), ite_eq_left hd1]
  have hy8_dist : y8Fan V E (v, w) = dist w1 u := by
    change y5Fan V E (Function.invFun (fFanPairExt 0 V E) (v, w)) = dist w1 u
    rw [hinv_d]
    have hw1v1 : (w1, v) ∈ dart1OfFan V E := by rw [hw1_eq_w']; exact hw'v1
    have h := (ys_eq_alt hfan hw1v1).2.2.2.2.1
    rw [hσw1v] at h; exact h
  have hy9_dist : y9Fan V E (v, w) = dist w u := by
    change dist (fFanPairExt 0 V E (v, w)).1 (fFanPairExt 0 V E (v, w)).2 = dist w u
    rw [hf1]
  have hvw1E : ({v, w1} : Set V3) ∈ E :=
    (properties_of_setOfEdge_fan 0 V E v w1 hfan).mpr
      (sigma_fan_in_setOfEdge hfan ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1))
  have hv_bnd : 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2.52 := by
    have h := yk_norm_v hsub (FAN_in_setOfEdge 0 V E v w hfan hd1).1
    exact ⟨h.1, h.2.trans_eq two_mul_h0⟩
  have hw_bnd : 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2.52 := by
    have h := yk_norm_v hsub (FAN_in_setOfEdge 0 V E v w hfan hd1).2.1
    exact ⟨h.1, h.2.trans_eq two_mul_h0⟩
  have hw1_bnd : 2 ≤ ‖w1‖ ∧ ‖w1‖ ≤ 2.52 := by
    have h := yk_norm_v hsub (FAN_in_setOfEdge 0 V E v w1 hfan hvw1E).2.1
    exact ⟨h.1, h.2.trans_eq two_mul_h0⟩
  have hu_bnd : 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 2.52 := by
    have h := yk_norm_v hsub (FAN_in_setOfEdge 0 V E w u hfan hwu1).2.1
    exact ⟨h.1, h.2.trans_eq two_mul_h0⟩
  have h5_lo : 2 ≤ dist v w1 := by rw [← hy5_dist]; exact y5_lo hfan hpack hd1
  have h8_lo : 2 ≤ dist w1 u := by
    rw [← hy8_dist]
    change 2 ≤ y5Fan V E (Function.invFun (fFanPairExt 0 V E) (v, w))
    rw [hinv_d]; exact y5_lo hfan hpack (by rw [hw1_eq_w']; exact hw'v1)
  have h9_lo : 2 ≤ dist w u := by
    change (2 : ℝ) ≤ y6Fan (w, u); exact y6_lo hfan hpack hwu1
  have h4_lo' : (2.52 : ℝ) ≤ dist w w1 := by rwa [← hy4_dist]
  have h4_hi' : dist w w1 ≤ sqrt8 := by rwa [← hy4_dist]
  have h5_hi' : dist v w1 ≤ 2.52 := by rwa [← hy5_dist]
  have h6_lo' : (2.52 : ℝ) ≤ dist v w := by change (2.52 : ℝ) ≤ y6Fan (v, w); exact hb6.1
  have h6_hi' : dist v w ≤ sqrt8 := by change y6Fan (v, w) ≤ sqrt8; exact hb6.2
  have h8_hi' : dist w1 u ≤ 2.52 := by rwa [← hy8_dist]
  have h9_hi' : dist w u ≤ 2.52 := by rwa [← hy9_dist]
  intro f hf
  have hfaces := faces_addDiag hfan hfs hd_fan hfan2
  dsimp only at hfaces
  rw [hfaces] at hf
  rcases hf with rfl | rfl | ⟨hf_old, hf_ne⟩
  · -- On the first face, `y5 ≤ 2.52` and both `y4` and `y6` lie in `[2.52, √8]`.
    -- Swap (1 2)(4 5) to apply `apex_A`.
    have hfan2' : FAN 0 V (splitFanEdge V E v w) := hsplit.1
    have hexpl := face_split_fan_face_explicit hfan hfs hd_fan hfan2' h3
    have hcard1 : ((hypermapOfFanTl V (addDiag V E (v, w)) hfan2).face (v, w)).ncard = 3 :=
      (face_ncard_congr_E hadd hfan2 hfan2' (v, w)).trans hexpl.2.2.1
    have hvw2 : (v, w) ∈ dart1OfFan V (addDiag V E (v, w)) := by
      rw [hadd]; exact dart1_subset_splitFanEdge v w hd1
    have htaum := dart3_tauVEF_eq_taum hfan2 hfs2 hsub ⟨mem_dartsTl hvw2, hcard1⟩
    rw [htaum]
    have hσ1 : sigmaFan 0 V (addDiag V E (v, w)) v w = w1 := by
      rw [hadd]; exact sigmaFan_split_vw hfan hfs hd1 h3
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hfan2 hvw2
    rw [e1, e2, e3, e4, e5, e6, hσ1,
      (taum_sym2 ‖v‖ ‖w‖ ‖w1‖ (dist w w1) (dist v w1) (dist v w)).1]
    exact taum_nonneg_of_apex_A hlpineq hw_bnd hv_bnd hw1_bnd
      ⟨h5_lo, h5_hi'⟩ ⟨h4_lo', h4_hi'⟩ ⟨h6_lo', h6_hi'⟩
  · -- Face 2: `(w1, w)` has `y4' ∈ [2.52, √8]` and `y8, y9 ≤ 2.52` → `apex_flat`!
    have hfan2' : FAN 0 V (splitFanEdge V E v w) := hsplit.1
    have hexpl := face_split_fan_face_explicit hfan hfs hd_fan hfan2' h3
    have hcard2 : ((hypermapOfFanTl V (addDiag V E (v, w)) hfan2).face (w1, w)).ncard = 3 := by
      have hc := hexpl.2.2.2.1
      rw [h4] at hc
      exact (face_ncard_congr_E hadd hfan2 hfan2' (w1, w)).trans hc
    have hw1w2 : (w1, w) ∈ dart1OfFan V (addDiag V E (v, w)) := by
      rw [hadd]; change ({w1, w} : Set V3) ∈ splitFanEdge V E v w
      rw [Set.pair_comm]; exact Set.mem_insert _ _
    have htaum := dart3_tauVEF_eq_taum hfan2 hfs2 hsub ⟨mem_dartsTl hw1w2, hcard2⟩
    rw [htaum]
    have hσ2 : sigmaFan 0 V (addDiag V E (v, w)) w1 w = u := by
      rw [hadd, sigmaFan_split_w1w hfan hfs hd1 h3, hσw1v]
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hfan2 hw1w2
    rw [e1, e2, e3, e4, e5, e6, hσ2, dist_comm w1 w, taum_swap13]
    exact taum_nonneg_of_apex_flat hlpineq hu_bnd hw_bnd hw1_bnd
      ⟨h4_lo', h4_hi'⟩ ⟨h8_lo, h8_hi'⟩ ⟨h9_lo, h9_hi'⟩
  · rw [hadd, tau_split_fan_face_eq hfan hfs hd_fan hf_old hf_ne]
    exact htau f hf_old

/-- **Pentagon 1-diagonal split (`lp_tau_split5_one_diag`)**:
The triangle `(v, w)` unconditionally satisfies `0 ≤ tauVEF` via `apex_flat`
(`hlpineq "6988401556"`); untouched faces keep `tauVEF ≥ 0` via `tau_split_fan_face_eq`;
the remaining 4-face `(w1, w)` discharges via `htau_q` (the `quad_pro` bound
`0 ≤ tauVEF_p2 V E₂ (H2.face (w1, w))`). -/
theorem lpTau_split5_one_diag_of_quad {V : Set V3} {E : Set (Set V3)} (hlpfan : LpFan V E)
    (htau : LpTau V E hlpfan.1) (hlpineq : LpIneqs)
    {d : V3 × V3} (hd5 : d ∈ dartsK 5 (hypermapOfFanTl V E hlpfan.1))
    (hfan2 : FAN 0 V (addDiag V E d))
    (hb5 : y5Fan V E d ≤ 2.52) (hb6 : y6Fan d ≤ 2.52) (hy4 : y4pFan V E d ≤ sqrt8)
    (htau_q : 0 ≤ tauVEF_p2 V (addDiag V E d)
      ((hypermapOfFanTl V (addDiag V E d) hfan2).face (sigmaFan 0 V E d.1 d.2, d.2))) :
    LpTau V (addDiag V E d) hfan2 := by
  rcases d with ⟨v, w⟩
  have hfan := hlpfan.1
  have hfs := hlpfan.2.1
  have hsub := hlpfan.2.2.2.1
  have hpack := hlpfan.2.2.2.2
  have hd1 : (v, w) ∈ dart1OfFan V E := dartsTl_mem hd5.1
  have hd_fan : (v, w) ∈ dartOfFan V E := Or.inr hd1
  have h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard := by rw [hd5.2]; omega
  have hadd : addDiag V E (v, w) = splitFanEdge V E v w := by
    rw [addDiag_of_mem hd1]; rfl
  have hsplit := fan_split_fan_face hfan hfs hd_fan
  have hfs2 : FullySurrounded V (addDiag V E (v, w)) := by rw [hadd]; exact hsplit.2.2
  set w1 := sigmaFan 0 V E v w with hw1_def
  have hy4_lo : (2.52 : ℝ) ≤ y4pFan V E (v, w) := y4pFan_ge_252_of_lpFan hlpfan hd1 h3
  have hy4_dist : y4pFan V E (v, w) = dist w w1 := (ys_eq_alt hfan hd1).2.2.2.1
  have hy5_dist : y5Fan V E (v, w) = dist v w1 := (ys_eq_alt hfan hd1).2.2.2.2.1
  have hy6_dist : y6Fan (v, w) = dist v w := rfl
  have hvw1E : ({v, w1} : Set V3) ∈ E :=
    (properties_of_setOfEdge_fan 0 V E v w1 hfan).mpr
      (sigma_fan_in_setOfEdge hfan ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1))
  have hv_bnd : 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2.52 := by
    have h := yk_norm_v hsub (FAN_in_setOfEdge 0 V E v w hfan hd1).1
    exact ⟨h.1, h.2.trans_eq two_mul_h0⟩
  have hw_bnd : 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2.52 := by
    have h := yk_norm_v hsub (FAN_in_setOfEdge 0 V E v w hfan hd1).2.1
    exact ⟨h.1, h.2.trans_eq two_mul_h0⟩
  have hw1_bnd : 2 ≤ ‖w1‖ ∧ ‖w1‖ ≤ 2.52 := by
    have h := yk_norm_v hsub (FAN_in_setOfEdge 0 V E v w1 hfan hvw1E).2.1
    exact ⟨h.1, h.2.trans_eq two_mul_h0⟩
  have h5_lo : 2 ≤ dist v w1 := by rw [← hy5_dist]; exact y5_lo hfan hpack hd1
  have h6_lo : 2 ≤ dist v w := by rw [← hy6_dist]; exact y6_lo hfan hpack hd1
  have h4_lo' : (2.52 : ℝ) ≤ dist w w1 := by rwa [← hy4_dist]
  have h4_hi' : dist w w1 ≤ sqrt8 := by rwa [← hy4_dist]
  have h5_hi' : dist v w1 ≤ 2.52 := by rwa [← hy5_dist]
  have h6_hi' : dist v w ≤ 2.52 := by rwa [← hy6_dist]
  intro f hf
  have hfaces := faces_addDiag hfan hfs hd_fan hfan2
  dsimp only at hfaces
  rw [hfaces] at hf
  rcases hf with rfl | rfl | ⟨hf_old, hf_ne⟩
  · have hfan2' : FAN 0 V (splitFanEdge V E v w) := hsplit.1
    have hexpl := face_split_fan_face_explicit hfan hfs hd_fan hfan2' h3
    have hcard1 : ((hypermapOfFanTl V (addDiag V E (v, w)) hfan2).face (v, w)).ncard = 3 :=
      (face_ncard_congr_E hadd hfan2 hfan2' (v, w)).trans hexpl.2.2.1
    have hvw2 : (v, w) ∈ dart1OfFan V (addDiag V E (v, w)) := by
      rw [hadd]; exact dart1_subset_splitFanEdge v w hd1
    have htaum := dart3_tauVEF_eq_taum hfan2 hfs2 hsub ⟨mem_dartsTl hvw2, hcard1⟩
    rw [htaum]
    have hσ1 : sigmaFan 0 V (addDiag V E (v, w)) v w = w1 := by
      rw [hadd]; exact sigmaFan_split_vw hfan hfs hd1 h3
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hfan2 hvw2
    rw [e1, e2, e3, e4, e5, e6, hσ1]
    exact taum_nonneg_of_apex_flat hlpineq hv_bnd hw_bnd hw1_bnd
      ⟨h4_lo', h4_hi'⟩ ⟨h5_lo, h5_hi'⟩ ⟨h6_lo, h6_hi'⟩
  · exact htau_q
  · rw [hadd, tau_split_fan_face_eq hfan hfs hd_fan hf_old hf_ne]
    exact htau f hf_old


end Kepler.Text.LP.GeoCore.SplitTau
