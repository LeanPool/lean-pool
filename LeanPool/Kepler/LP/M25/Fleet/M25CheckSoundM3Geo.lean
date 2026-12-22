/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.M25.Fleet.M25PathStateSound
public import LeanPool.Kepler.LP.GeoCore.LpGeoCoreXBody

/-!
# M25Check Sound M3Geo

Kepler.Text.LP.M25.Fleet.M25CheckSoundM3Geo — General-`E` real-row supplies
  for ALL 100 `M3Fam` families (80 universal + 20 untouched-root-face via `st0`)
  + top-level `m3Row_sound_geo` dispatcher, lane `hlp-h2b-m25-close-w1`, 2026-12-10.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section


namespace Kepler.Text.LP.M25.Fleet.Sound

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs listOfDarts findFaceDarts prevEl nextEl fList GoodList)
open Kepler.Graphs (fgraph)
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.RealConst
open Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge
open Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums
open Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.SplitFan
open Kepler.Text.LP.GeoCore.SplitListComb
open Kepler.Text.LP.GeoCore.SplitTransport
open Kepler.Text.LP.GeoCore.SplitTau
open Kepler.Text.LP.GeoCore.TreeOKR2F
open Kepler.Text.LP.GeoCore.SplitTauPent
open Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.GeoCore.GeoCoreXBody
open Kepler.Text.LP.M3.Core
open Kepler.Text.LP.M3.Sound
open Kepler.Text.LP.M25.Fleet.Core

private theorem faceOf_lt_of_mem (g : GraphData) {d : Nat × Nat} (hd : d ∈ g.darts) :
    g.faceOf d < g.faces.length := by
  have hd' : ∃ ps ∈ g.pairLists, d ∈ ps := by
    unfold GraphData.darts at hd; exact List.mem_flatten.mp hd
  obtain ⟨ps, hps, hdm⟩ := hd'
  have hex : ∃ ps ∈ g.pairLists, (fun f => f.contains d) ps = true :=
    ⟨ps, hps, List.elem_eq_true_of_mem hdm⟩
  have hsome : (g.pairLists.findIdx? (fun f => f.contains d)).isSome = true := by
    rw [List.findIdx?_isSome]; exact List.any_eq_true.mpr hex
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hsome
  have hlt : k < g.pairLists.length := (List.findIdx?_eq_some_iff_getElem.mp hk).1
  unfold GraphData.faceOf
  rw [hk, Option.getD_some]
  simpa [GraphData.pairLists] using hlt

private theorem faceOf_eq_of_nodup (g : GraphData) (hnd : g.darts.Nodup)
    {j : Nat} (hj : j < g.pairLists.length) {d : Nat × Nat} (hd : d ∈ g.pairLists[j]) :
    g.faceOf d = j := by
  have hfind : g.pairLists.findIdx? (fun f => f.contains d) = some j := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hj, List.elem_eq_true_of_mem hd, fun k hkj => ?_⟩
    cases hb : g.pairLists[k].contains d with
    | false => exact Bool.false_ne_true
    | true =>
      exfalso
      have hdk : d ∈ g.pairLists[k] := List.mem_of_elem_eq_true hb
      have hsub : ∀ (l : List (List (Nat × Nat))), l.flatten.Nodup →
          ∀ {a b : Nat} (ha : a < l.length) (hb' : b < l.length), a < b → d ∈ l[a] → d ∈ l[b] →
            False := by
        intro l
        induction l with
        | nil => intro _ _ _ ha; simp at ha
        | cons x xs ih =>
          intro hnd' a b ha hb' hab hda hdb
          rw [List.flatten_cons, List.nodup_append] at hnd'
          cases a with
          | zero =>
            cases b with
            | zero => omega
            | succ b' =>
              have hblt : b' < xs.length := by simpa using hb'
              have hdb' : d ∈ xs.flatten := List.mem_flatten.mpr ⟨xs[b'], List.getElem_mem hblt,
                hdb⟩
              exact hnd'.2.2 d hda d hdb' rfl
          | succ a' =>
            cases b with
            | zero => omega
            | succ b' =>
              exact ih hnd'.2.1 (by simpa using ha) (by simpa using hb') (by omega) hda hdb
      exact hsub g.pairLists hnd (lt_trans hkj hj) hj hkj hdk hd
  unfold GraphData.faceOf; rw [hfind, Option.getD_some]

private theorem blt_of_if_bool {a b : Nat} {P : Bool}
    (h : (if Nat.blt a b then P else false) = true) : a < b := by
  by_contra hlt
  have hbf : Nat.blt a b = false := by
    cases hb : Nat.blt a b with
    | false => rfl
    | true => exact absurd (Nat.blt_eq.mp hb) hlt
  rw [hbf] at h; cases h

private theorem blt_of_if_opt {α : Type} {a b : Nat} {f : Option α}
    (h : (if Nat.blt a b then f else none).isSome = true) : a < b := by
  by_contra hlt
  have hbf : Nat.blt a b = false := by
    cases hb : Nat.blt a b with
    | false => rfl
    | true => exact absurd (Nat.blt_eq.mp hb) hlt
  rw [hbf] at h; cases h

/-! ## §6 General-`E` Real-Row Supplies for ALL 100 `M3Fam` Families -/

/-- General-`E` `tau_hi`: holds on ANY `LpGeoState` (from `st.hlptau` + `st.hc`, no `hE`!). -/
theorem mSatRX_tau_hi_gen (st : LpGeoState) {i : Nat} (hi : i ∈ faceIdx st.ctx.gdata) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata (.inl .tau_hi) i) := by
  have hf_mem := lpFanFace_mem_faceSet st.ctx hi
  have hfinFS : (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).faceSet.Finite :=
    (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).faceSet_finite
  have hle_sum : tauVEF_p2 st.ctx.V st.ctx.E (lpFanFace st.ctx.V st.ctx.E st.ctx.hfan st.ctx.g
    st.ctx.gdata i)
      ≤ setSum (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).faceSet
          (fun f' => tauVEF_p2 st.ctx.V st.ctx.E f') := by
    rw [setSum, dite_eq_left hfinFS]
    exact Finset.single_le_sum (fun x hx => st.hlptau x (hfinFS.mem_toFinset.mp hx))
      (hfinFS.mem_toFinset.mpr hf_mem)
  have hsum := sum_tauVEF_upper_bound st.ctx.V st.ctx.E st.ctx.hfan st.ctx.hlpfan.2.1 (le_of_lt
    st.hc.2.2.1)
  have htgt_eq : tgt = ((tgtM : ℚ) : ℝ) := by unfold tgt tgtM; norm_num
  unpack_row
  change |tauVEF_p2 st.ctx.V st.ctx.E (lpFanFace st.ctx.V st.ctx.E st.ctx.hfan st.ctx.g st.ctx.gdata
    i)| ≤ _
  rw [abs_of_nonneg (st.hlptau _ hf_mem)]
  linarith [four_pi_sub_20_sol0_lt_tgt]

/-- General-`E` `ye_hi`, `y4_hi`, `y5_hi`, `y6_hi` (all have RHS = `3`!): hold from `all_edges_le3`!
-/
theorem mSatRX_edges_le3_gen {st0 : LpGeoState} {ps : PathState} {st : LpGeoState} (hpv :
  PathStateValid st0 ps st)
    {i : Nat} (hi : i ∈ dartIdx st.ctx.gdata) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata (.inl .ye_hi) i) ∧
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata (.inl .y4_hi) i) ∧
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata (.inl .y5_hi) i) ∧
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata (.inl .y6_hi) i) := by
  have hd : dr st.ctx.gdata i ∈ listOfDarts st.ctx.L := st.ctx.dr_mem_darts hi
  have hnx : st.ctx.gdata.nextDart (dr st.ctx.gdata i) ∈ listOfDarts st.ctx.L := by
    have hd' : dr { faces := st.ctx.L } i ∈ listOfDarts st.ctx.L := hd
    change ({ faces := st.ctx.L } : GraphData).nextDart (dr { faces := st.ctx.L } i) ∈ listOfDarts
      st.ctx.L
    rw [graphData_nextDart_eq_fList hd']
    obtain ⟨ps', hps', hdm⟩ := List.mem_flatten.mp hd'
    obtain ⟨fL, hfL, rfl⟩ := List.mem_map.mp hps'
    have hff := Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL hdm
    exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL, by
      rw [fList, hff]
      exact nextEl_mem_of_mem hdm⟩
  have hpr : st.ctx.gdata.prevDart (dr st.ctx.gdata i) ∈ listOfDarts st.ctx.L := by
    have hd' : dr { faces := st.ctx.L } i ∈ listOfDarts st.ctx.L := hd
    change ({ faces := st.ctx.L } : GraphData).prevDart (dr { faces := st.ctx.L } i) ∈ listOfDarts
      st.ctx.L
    rw [graphData_prevDart_eq_prevEl hd']
    obtain ⟨ps', hps', hdm⟩ := List.mem_flatten.mp hd'
    obtain ⟨fL, hfL, rfl⟩ := List.mem_map.mp hps'
    have hff := Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL hdm
    exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL, by
      rw [hff]
      exact prevEl_mem_of_mem hdm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unpack_row; unfold lpyeFan; rw [st.ctx.hgdec]; exact hpv.all_edges_le3 _ hd
  · unpack_row; unfold y4Fan
    have h := st.ctx.g_nextDart hd
    change dist (fFanPairExt 0 st.ctx.V st.ctx.E (st.ctx.g (dr st.ctx.gdata i))).1
      (fFanPairExt 0 st.ctx.V st.ctx.E (st.ctx.g (dr st.ctx.gdata i))).2 ≤ 3
    rw [← h, st.ctx.hgdec]; exact hpv.all_edges_le3 _ hnx
  · unpack_row; unfold y5Fan
    have h := st.ctx.g_prevDart hd
    change dist (Function.invFun (fFanPairExt 0 st.ctx.V st.ctx.E) (st.ctx.g (dr st.ctx.gdata i))).1
      (Function.invFun (fFanPairExt 0 st.ctx.V st.ctx.E) (st.ctx.g (dr st.ctx.gdata i))).2 ≤ 3
    rw [← h, st.ctx.hgdec]; exact hpv.all_edges_le3 _ hpr
  · unpack_row; unfold y6Fan; rw [st.ctx.hgdec]; exact hpv.all_edges_le3 _ hd

/-- Pointwise equality of all dart & face LP variables between `st` and root `st0`
on any untouched original root face `fL = ps.faces[fi]`! -/
theorem untouchedFace_point_eq {st0 : LpGeoState} {ps : PathState} {st : LpGeoState} (hpv :
  PathStateValid st0 ps st)
    {fi : Nat} (hfi : fi < ps.faces.length) (hold : ps.oldFlags.getD fi false = true) :
    let fL := ps.faces[fi]
    ∃ fi0 : Nat, ∃ hfi0 : fi0 < st0.ctx.L.length, st0.ctx.L[fi0] = fL ∧
    st.ctx.P (.inl (.tau fi)) = st0.ctx.P (.inl (.tau fi0)) ∧
    ∀ d ∈ Kepler.Assembly.listPairs fL,
      d ∈ listOfDarts st.ctx.L ∧ d ∈ listOfDarts st0.ctx.L ∧
      st.ctx.gdata.faceOf d = fi ∧ st0.ctx.gdata.faceOf d = fi0 ∧
      st.ctx.P (.inl (.azim d)) = st0.ctx.P (.inl (.azim d)) ∧
      st.ctx.P (.azim2 d) = st0.ctx.P (.azim2 d) ∧
      st.ctx.P (.azim3 d) = st0.ctx.P (.azim3 d) ∧
      st.ctx.P (.inl (.rhazim d)) = st0.ctx.P (.inl (.rhazim d)) ∧
      st.ctx.P (.rhazim2 d) = st0.ctx.P (.rhazim2 d) ∧
      st.ctx.P (.rhazim3 d) = st0.ctx.P (.rhazim3 d) ∧
      st.ctx.P (.inl (.ye d)) = st0.ctx.P (.inl (.ye d)) ∧
      st.ctx.P (.inl (.y1 d)) = st0.ctx.P (.inl (.y1 d)) ∧
      st.ctx.P (.inl (.y2 d)) = st0.ctx.P (.inl (.y2 d)) ∧
      st.ctx.P (.inl (.y3 d)) = st0.ctx.P (.inl (.y3 d)) ∧
      st.ctx.P (.inl (.y4 d)) = st0.ctx.P (.inl (.y4 d)) ∧
      st.ctx.P (.inl (.y5 d)) = st0.ctx.P (.inl (.y5 d)) ∧
      st.ctx.P (.inl (.y6 d)) = st0.ctx.P (.inl (.y6 d)) ∧
      st.ctx.P (.y8 d) = st0.ctx.P (.y8 d) ∧
      st.ctx.P (.y9 d) = st0.ctx.P (.y9 d) := by
  have hu := hpv.old_spec fi hfi hold
  obtain ⟨fi0, hfi0, hL0_eq⟩ := List.mem_iff_getElem.mp hu.1
  refine ⟨fi0, hfi0, hL0_eq, ?_, ?_⟩
  · -- `tau fi = tau fi0`
    have hfL_st00 : ps.faces[fi] ∈ st.ctx.L := by rw [hpv.faces_eq]; exact List.getElem_mem hfi
    have hne : ps.faces[fi] ≠ [] := st.ctx.hL.2.1 _ hfL_st00
    have hpos : 0 < (Kepler.Assembly.listPairs ps.faces[fi]).length := by
      rw [listPairs_length]; exact List.length_pos_of_ne_nil hne
    have hrep_eq : repDart st.ctx.gdata fi = repDart st0.ctx.gdata fi0 := by
      unfold repDart
      have hg1 : st.ctx.gdata.faces.getD fi [] = ps.faces[fi] := by
        change st.ctx.L.getD fi [] = _; rw [hpv.faces_eq, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hfi, Option.getD_some]
      have hg0 : st0.ctx.gdata.faces.getD fi0 [] = ps.faces[fi] := by
        change st0.ctx.L.getD fi0 [] = _; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
          hfi0, Option.getD_some, hL0_eq]
      rw [hg1, hg0]
    have hrep_mem : repDart st.ctx.gdata fi ∈ Kepler.Assembly.listPairs ps.faces[fi] := by
      unfold repDart
      have hg1 : st.ctx.gdata.faces.getD fi [] = ps.faces[fi] := by
        change st.ctx.L.getD fi [] = _; rw [hpv.faces_eq, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hfi, Option.getD_some]
      rw [hg1, graphData_listPairs_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos,
        Option.getD_some]
      exact List.getElem_mem hpos
    have htau := (hu.2 _ hrep_mem).2.2.2
    change |tauVEF_p2 st.ctx.V st.ctx.E
      (lpFanFace st.ctx.V st.ctx.E st.ctx.hfan st.ctx.g st.ctx.gdata fi)| =
      |tauVEF_p2 st0.ctx.V st0.ctx.E (lpFanFace st0.ctx.V st0.ctx.E st0.ctx.hfan st0.ctx.g
        st0.ctx.gdata fi0)|
    unfold lpFanFace; rw [← hrep_eq, htau]
  · -- Per-dart variable equalities on `fL`
    intro d hd
    have hfL_st : ps.faces[fi] ∈ st.ctx.L := by rw [hpv.faces_eq]; exact List.getElem_mem hfi
    have hfL_st0 : ps.faces[fi] ∈ st0.ctx.L := hu.1
    have hdL : d ∈ listOfDarts st.ctx.L := List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL_st, hd⟩
    have hdL0 : d ∈ listOfDarts st0.ctx.L := List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL_st0,
      hd⟩
    have hff_st : findFaceDarts st.ctx.L d = Kepler.Assembly.listPairs ps.faces[fi] :=
      Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL_st hd
    have hff_st0 : findFaceDarts st0.ctx.L d = Kepler.Assembly.listPairs ps.faces[fi] :=
      Kepler.Text.TameLp.findFaceDarts_eq_of_mem st0.ctx.hL.1 hfL_st0 hd
    have hfi_eq : st.ctx.gdata.faceOf d = fi := by
      have hnd : st.ctx.gdata.darts.Nodup := (graphData_darts_eq st.ctx.L) ▸ st.ctx.hL.1
      have hfi_lt : fi < st.ctx.gdata.pairLists.length := by simpa [GraphData.pairLists,
        LpGeoCtx.gdata, hpv.faces_eq] using hfi
      have hd_in : d ∈ st.ctx.gdata.pairLists[fi] := by
        simp only [GraphData.pairLists, LpGeoCtx.gdata, List.getElem_map]
        rw [graphData_listPairs_eq]; convert hd using 2; simp [hpv.faces_eq]
      exact faceOf_eq_of_nodup st.ctx.gdata hnd hfi_lt hd_in
    have hfi0_eq : st0.ctx.gdata.faceOf d = fi0 := by
      have hnd0 : st0.ctx.gdata.darts.Nodup := (graphData_darts_eq st0.ctx.L) ▸ st0.ctx.hL.1
      have hfi0_lt : fi0 < st0.ctx.gdata.pairLists.length := by simpa [GraphData.pairLists,
        LpGeoCtx.gdata] using hfi0
      have hd_in0 : d ∈ st0.ctx.gdata.pairLists[fi0] := by
        simp only [GraphData.pairLists, LpGeoCtx.gdata, List.getElem_map]
        rw [graphData_listPairs_eq, hL0_eq]; exact hd
      exact faceOf_eq_of_nodup st0.ctx.gdata hnd0 hfi0_lt hd_in0
    have hnx_eq : st.ctx.gdata.nextDart d = st0.ctx.gdata.nextDart d := by
      simp only [LpGeoCtx.gdata]
      rw [graphData_nextDart_eq_fList hdL, graphData_nextDart_eq_fList hdL0, fList, fList, hff_st,
        hff_st0]
    have hpr_eq : st.ctx.gdata.prevDart d = st0.ctx.gdata.prevDart d := by
      simp only [LpGeoCtx.gdata]
      rw [graphData_prevDart_eq_prevEl hdL, graphData_prevDart_eq_prevEl hdL0, hff_st, hff_st0]
    have hnx_mem : st.ctx.gdata.nextDart d ∈ Kepler.Assembly.listPairs ps.faces[fi] := by
      simp only [LpGeoCtx.gdata]
      rw [graphData_nextDart_eq_fList hdL, fList, hff_st]; exact nextEl_mem_of_mem hd
    have hpr_mem : st.ctx.gdata.prevDart d ∈ Kepler.Assembly.listPairs ps.faces[fi] := by
      simp only [LpGeoCtx.gdata]
      rw [graphData_prevDart_eq_prevEl hdL, hff_st]; exact prevEl_mem_of_mem hd
    have hg_d : ∀ x, st.ctx.g x = st0.ctx.g x := fun x => by rw [st.ctx.hgdec, st0.ctx.hgdec,
      hpv.st0_h]
    have hf_d : fFanPairExt 0 st.ctx.V st.ctx.E (st.ctx.g d) = fFanPairExt 0 st0.ctx.V st0.ctx.E
      (st0.ctx.g d) := by
      rw [← st.ctx.g_nextDart hdL, ← st0.ctx.g_nextDart hdL0, hnx_eq, hg_d]
    have hinv_d : Function.invFun (fFanPairExt 0 st.ctx.V st.ctx.E) (st.ctx.g d) =
        Function.invFun (fFanPairExt 0 st0.ctx.V st0.ctx.E) (st0.ctx.g d) := by
      rw [← st.ctx.g_prevDart hdL, ← st0.ctx.g_prevDart hdL0, hpr_eq, hg_d]
    have haz_all : ∀ x ∈ Kepler.Assembly.listPairs ps.faces[fi],
        azimDart st.ctx.V st.ctx.E (st.ctx.g x) = azimDart st0.ctx.V st0.ctx.E (st0.ctx.g x) :=
      fun x hx => (hu.2 x hx).2.2.1
    have hσ_all : ∀ x ∈ Kepler.Assembly.listPairs ps.faces[fi],
        sigmaFan 0 st.ctx.V st.ctx.E (st.ctx.h x.1) (st.ctx.h x.2) =
          sigmaFan 0 st0.ctx.V st0.ctx.E (st0.ctx.h x.1) (st0.ctx.h x.2) :=
      fun x hx => (hu.2 x hx).2.1
    refine ⟨hdL, hdL0, hfi_eq, hfi0_eq, haz_all d hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · -- azim2
      change azimDart _ _ (fFanPairExt _ _ _ (st.ctx.g d)) = azimDart _ _ (fFanPairExt _ _ _
        (st0.ctx.g d))
      rw [← st.ctx.g_nextDart hdL, ← st0.ctx.g_nextDart hdL0, ← hnx_eq]; exact haz_all _ hnx_mem
    · -- azim3
      change azimDart _ _ (Function.invFun (fFanPairExt _ _ _) (st.ctx.g d)) =
        azimDart _ _ (Function.invFun (fFanPairExt _ _ _) (st0.ctx.g d))
      rw [← st.ctx.g_prevDart hdL, ← st0.ctx.g_prevDart hdL0, ← hpr_eq]; exact haz_all _ hpr_mem
    · -- rhazim
      change lprhoFan (st.ctx.g d).1 * azimDart _ _ (st.ctx.g d) =
        lprhoFan (st0.ctx.g d).1 * azimDart _ _ (st0.ctx.g d)
      rw [haz_all d hd, hg_d]
    · -- rhazim2
      change lprhazimFan _ _ (fFanPairExt _ _ _ (st.ctx.g d)) = lprhazimFan _ _ (fFanPairExt _ _ _
        (st0.ctx.g d))
      rw [← st.ctx.g_nextDart hdL, ← st0.ctx.g_nextDart hdL0, ← hnx_eq]
      change lprhoFan (st.ctx.g _).1 * azimDart _ _ (st.ctx.g _) =
        lprhoFan (st0.ctx.g _).1 * azimDart _ _ (st0.ctx.g _)
      rw [haz_all _ hnx_mem, hg_d]
    · -- rhazim3
      change lprhazimFan _ _ (Function.invFun (fFanPairExt _ _ _) (st.ctx.g d)) =
        lprhazimFan _ _ (Function.invFun (fFanPairExt _ _ _) (st0.ctx.g d))
      rw [← st.ctx.g_prevDart hdL, ← st0.ctx.g_prevDart hdL0, ← hpr_eq]
      change lprhoFan (st.ctx.g _).1 * azimDart _ _ (st.ctx.g _) =
        lprhoFan (st0.ctx.g _).1 * azimDart _ _ (st0.ctx.g _)
      rw [haz_all _ hpr_mem, hg_d]
    · -- ye
      change lpyeFan (st.ctx.g d) = lpyeFan (st0.ctx.g d); rw [hg_d]
    · -- y1
      change y1Fan (st.ctx.g d) = y1Fan (st0.ctx.g d); rw [hg_d]
    · -- y2
      change y2Fan (st.ctx.g d) = y2Fan (st0.ctx.g d); rw [hg_d]
    · -- y3
      change y3Fan _ _ (st.ctx.g d) = y3Fan _ _ (st0.ctx.g d)
      unfold y3Fan; rw [hinv_d]
    · -- y4
      change y4Fan _ _ (st.ctx.g d) = y4Fan _ _ (st0.ctx.g d)
      unfold y4Fan; rw [hf_d]
    · -- y5
      change y5Fan _ _ (st.ctx.g d) = y5Fan _ _ (st0.ctx.g d)
      unfold y5Fan; rw [hinv_d]
    · -- y6
      change y6Fan (st.ctx.g d) = y6Fan (st0.ctx.g d); rw [hg_d]
    · -- y8
      change y5Fan _ _ (Function.invFun (fFanPairExt _ _ _) (st.ctx.g d)) =
        y5Fan _ _ (Function.invFun (fFanPairExt _ _ _) (st0.ctx.g d))
      rw [← st.ctx.g_prevDart hdL, ← st0.ctx.g_prevDart hdL0, ← hpr_eq]
      have hprL : st.ctx.gdata.prevDart d ∈ listOfDarts st.ctx.L :=
        List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL_st, hpr_mem⟩
      have hprL0 : st.ctx.gdata.prevDart d ∈ listOfDarts st0.ctx.L :=
        List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL_st0, hpr_mem⟩
      have hff_pr : findFaceDarts st.ctx.L (st.ctx.gdata.prevDart d) = Kepler.Assembly.listPairs
        ps.faces[fi] :=
        Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL_st hpr_mem
      have hff_pr0 : findFaceDarts st0.ctx.L (st.ctx.gdata.prevDart d) = Kepler.Assembly.listPairs
        ps.faces[fi] :=
        Kepler.Text.TameLp.findFaceDarts_eq_of_mem st0.ctx.hL.1 hfL_st0 hpr_mem
      have hpp_eq : st.ctx.gdata.prevDart (st.ctx.gdata.prevDart d) = st0.ctx.gdata.prevDart
        (st.ctx.gdata.prevDart d) := by
        set d' := st.ctx.gdata.prevDart d
        change ({ faces := st.ctx.L } : GraphData).prevDart d' = ({ faces := st0.ctx.L } :
          GraphData).prevDart d'
        rw [graphData_prevDart_eq_prevEl hprL, graphData_prevDart_eq_prevEl hprL0, hff_pr, hff_pr0]
      unfold y5Fan
      rw [← st.ctx.g_prevDart hprL, ← st0.ctx.g_prevDart hprL0, hpp_eq, hg_d]
    · -- y9
      change y6Fan (fFanPairExt _ _ _ (st.ctx.g d)) = y6Fan (fFanPairExt _ _ _ (st0.ctx.g d))
      rw [hf_d]


end Kepler.Text.LP.M25.Fleet.Sound
