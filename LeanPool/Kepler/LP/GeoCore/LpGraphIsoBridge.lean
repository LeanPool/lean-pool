/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.GeoCore.LpRealEmitBridge

/-!
# Lp Graph Iso Bridge

Kepler.Text.LP.GeoCore.LpGraphIsoBridge — Structural bridge between
  `GraphData` (`LPRecipeG5Bridge`) and the list/fan hypermaps
  (`hypermapOfList`, `hypermapOfFanTl`) under `lp_cond`
  (lane `lp-hlp-ck23-modelsat-w1`, 2026-12-08).

  Provides:
  * §1 Exact equality of `GraphData` list operations (`listPairs`, `pairLists`,
    `darts`, `faceOf`, `nextDart`, `prevDart`, `dartsK`) with `GoodListDefs`.
  * §2 `LpGeoCtx` — bundled `lp_cond` witness `(V, E, hfan, L, g, h)` with
    canonical unperturbed geometric point `ctx.P := lpGeoPoint V E hfan g h ⟨L⟩`.
  * §3 Transport lemmas along `g` and `h` (`g_nextDart`, `g_prevDart`,
    `face_image_eq`, `list_face_eq_findFaceDarts`, `lpFanFace_faceOf_eq`,
    `g_dk_mem_dartsK`, `lpFanFace_eq_image_pk`, `nodeDarts_image_eq`).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Text.LP.GeoCore.Bridge

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (listPairs listOfDarts findFaceDarts eList fList nList nextEl prevEl GoodList)
open Kepler.Graphs
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.Cond

/-! ## §1 `GraphData` ↔ `GoodListDefs` exact identities -/

theorem graphData_rot1_eq (l : List ℕ) : GraphData.rot1 l = l.drop 1 ++ l.take 1 := by
  cases l <;> rfl

theorem graphData_listPairs_eq (l : List ℕ) :
    GraphData.listPairs l = Kepler.Assembly.listPairs l := by
  unfold GraphData.listPairs Kepler.Assembly.listPairs; rw [graphData_rot1_eq]

theorem graphData_pairLists_eq (L : fgraph ℕ) :
    GraphData.pairLists ⟨L⟩ = L.map Kepler.Assembly.listPairs :=
  List.map_congr_left (fun l _ => graphData_listPairs_eq l)

theorem graphData_darts_eq (L : fgraph ℕ) :
    GraphData.darts ⟨L⟩ = listOfDarts L := by
  unfold GraphData.darts listOfDarts; rw [graphData_pairLists_eq]

theorem graphData_darts_nodup {L : fgraph ℕ} (hL : GoodList L) :
    (GraphData.darts ⟨L⟩).Nodup := by
  rw [graphData_darts_eq]; exact hL.1

theorem pk_eq_listPairs_getD (L : fgraph ℕ) (i : Nat) :
    pk ⟨L⟩ i = Kepler.Assembly.listPairs (L.getD i []) := by
  unfold pk; rw [graphData_pairLists_eq]
  by_cases hi : i < L.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · have hge : L.length ≤ i := Nat.le_of_not_lt hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl

theorem listPairs_length (l : List ℕ) : (Kepler.Assembly.listPairs l).length = l.length := by
  unfold Kepler.Assembly.listPairs
  rw [List.length_zip, List.length_append, List.length_drop, List.length_take]; omega

private theorem getD_findIdx?_map_eq_find? {α β : Type} [BEq β] [LawfulBEq β]
    (L : List α) (f : α → List β) (d : β) (hmem : ∃ l ∈ L, d ∈ f l) :
    (L.map f).getD (((L.map f).findIdx? (fun s => s.contains d)).getD 0) []
      = f ((L.find? (fun l => decide (d ∈ f l))).getD (L.head (by
          rcases hmem with ⟨l, hl, _⟩; exact List.ne_nil_of_mem hl))) := by
  induction L with
  | nil => rcases hmem with ⟨_, hl, _⟩; simp at hl
  | cons a t ih =>
    by_cases hda : d ∈ f a
    · simp [List.findIdx?_cons, hda]
    · have hc : (f a).contains d = false := by simp [hda]
      have hd : decide (d ∈ f a) = false := decide_eq_false hda
      have hmem' : ∃ l ∈ t, d ∈ f l := by
        rcases hmem with ⟨l, hl, hdl⟩
        rcases List.mem_cons.mp hl with rfl | hlt
        · exact absurd hdl hda
        · exact ⟨l, hlt, hdl⟩
      have hex : ∃ idx, (t.map f).findIdx? (fun s => s.contains d) = some idx := by
        apply Option.isSome_iff_exists.mp
        rw [List.findIdx?_isSome, List.any_eq_true]
        rcases hmem' with ⟨l, hl, hdl⟩
        exact ⟨f l, List.mem_map_of_mem hl, by simp [hdl]⟩
      rcases hex with ⟨idx, hidx⟩
      have hfsome : ∃ l, t.find? (fun l => decide (d ∈ f l)) = some l := by
        apply Option.isSome_iff_exists.mp
        rw [List.find?_isSome]
        rcases hmem' with ⟨l, hl, hdl⟩
        exact ⟨l, hl, decide_eq_true hdl⟩
      rcases hfsome with ⟨l0, hl0⟩
      have hih := ih hmem'
      rw [hidx, hl0] at hih
      simp only [List.map_cons, List.findIdx?_cons, hc, hidx, Option.map_some,
        List.find?_cons, hd, hl0]
      exact hih

theorem graphData_faceAt_eq_findFaceDarts {L : fgraph ℕ} {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) :
    (GraphData.pairLists ⟨L⟩).getD (GraphData.faceOf ⟨L⟩ d) [] = findFaceDarts L d := by
  have hmem : ∃ l ∈ L, d ∈ Kepler.Assembly.listPairs l := by
    unfold listOfDarts at hd; rw [List.mem_flatten] at hd
    rcases hd with ⟨s, hs, hds⟩; rw [List.mem_map] at hs
    rcases hs with ⟨l, hl, rfl⟩; exact ⟨l, hl, hds⟩
  have h1 := getD_findIdx?_map_eq_find? L Kepler.Assembly.listPairs d hmem
  have hfsome : ∃ l, L.find? (fun l => decide (d ∈ Kepler.Assembly.listPairs l)) = some l := by
    apply Option.isSome_iff_exists.mp
    rw [List.find?_isSome]
    rcases hmem with ⟨l, hl, hdl⟩; exact ⟨l, hl, decide_eq_true hdl⟩
  rcases hfsome with ⟨l0, hl0⟩
  unfold GraphData.faceOf findFaceDarts
  rw [graphData_pairLists_eq, h1, hl0]; rfl

theorem graphData_nextDart_eq_fList {L : fgraph ℕ} {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) :
    GraphData.nextDart ⟨L⟩ d = fList L d := by
  unfold GraphData.nextDart GraphData.posInFace fList
  rw [graphData_faceAt_eq_findFaceDarts hd]
  exact (nextEl_eq_getD ((dart_in_face L d).mpr hd)).symm

theorem graphData_prevDart_eq_prevEl {L : fgraph ℕ} {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) :
    GraphData.prevDart ⟨L⟩ d = prevEl (findFaceDarts L d) d := by
  unfold GraphData.prevDart GraphData.posInFace
  rw [graphData_faceAt_eq_findFaceDarts hd]
  exact (la7_prevEl_getD ((dart_in_face L d).mpr hd)).symm

theorem mem_dartsK_spec {L : fgraph ℕ} (hL : GoodList L) {k : Nat} {d : ℕ × ℕ}
    (hd : d ∈ GraphData.dartsK ⟨L⟩ k) :
    d ∈ listOfDarts L ∧ (findFaceDarts L d).length = k := by
  unfold GraphData.dartsK at hd; rw [List.mem_flatten] at hd
  rcases hd with ⟨s, hs, hds⟩; rw [List.mem_filterMap] at hs
  rcases hs with ⟨⟨l, s'⟩, hzip, hopt⟩
  by_cases hlen : l.length = k
  · have hbeq : (l.length == k) = true := beq_iff_eq.mpr hlen
    simp only [hbeq, ite_true, Option.some.injEq] at hopt
    subst hopt
    rw [graphData_pairLists_eq] at hzip
    rcases List.mem_iff_getElem.mp hzip with ⟨j, hj, hj_eq⟩
    simp only [List.length_zip, List.length_map, min_self] at hj
    have hlj : L[j] = l := by simpa using congrArg Prod.fst hj_eq
    have hsj : Kepler.Assembly.listPairs L[j] = s' := by simpa using congrArg Prod.snd hj_eq
    have hl_mem : l ∈ L := hlj ▸ List.getElem_mem hj
    have hs_eq : s' = Kepler.Assembly.listPairs l := by rw [← hsj, hlj]
    rw [hs_eq] at hds
    have hdl : d ∈ listOfDarts L := by
      unfold listOfDarts; rw [List.mem_flatten]
      exact ⟨Kepler.Assembly.listPairs l, List.mem_map_of_mem hl_mem, hds⟩
    exact ⟨hdl, by rw [findFaceDarts_eq_of_mem hL.1 hl_mem hds, listPairs_length, hlen]⟩
  · simp [beq_false_of_ne hlen] at hopt

/-! ## §2 `LpGeoCtx`: bundled `lp_cond` witness & canonical geometric point -/

/-- Bundled `lp_cond` geometric context (extracted from `Contravening V` +
`FanHypermapIsoList` via `contraveningLpCondOfFanIso`). -/
structure LpGeoCtx where
  /-- Vertices of the geometric fan. -/
  V : Set V3
  /-- Undirected edges of the geometric fan. -/
  E : Set (Set V3)
  hfan : FAN 0 V E
  /-- Face cycles of the labeled graph isomorphic to the fan hypermap. -/
  L : fgraph ℕ
  hL : GoodList L
  hnodes : Kepler.Text.TameLp.GoodListNodesTl L hL
  /-- Map each labeled dart to its corresponding pair of geometric vertices. -/
  g : ℕ × ℕ → V3 × V3
  /-- Map each graph vertex label to the corresponding point of the fan. -/
  h : ℕ → V3
  hlpfan : LpFan V E
  hgBij : Set.BijOn g ↑(hypermapOfList L hL).darts ↑(hypermapOfFanTl V E hfan).darts
  hcomm : ∀ d ∈ (hypermapOfList L hL).darts,
      (hypermapOfFanTl V E hfan).edgeMap (g d) = g ((hypermapOfList L hL).edgeMap d) ∧
      (hypermapOfFanTl V E hfan).nodeMap (g d) = g ((hypermapOfList L hL).nodeMap d) ∧
      (hypermapOfFanTl V E hfan).faceMap (g d) = g ((hypermapOfList L hL).faceMap d)
  hbijH : Set.BijOn h (Kepler.Text.TameLp.elementsOfList L) V
  hgdec : ∀ d : ℕ × ℕ, g d = (h d.1, h d.2)
  hiff : ∀ x, x ∈ Kepler.Text.TameLp.elementsOfList L ↔ h x ∈ V

namespace LpGeoCtx

/-- Construct the indexed graph data from the listed face cycles. -/
def gdata (ctx : LpGeoCtx) : GraphData := ⟨ctx.L⟩

/-- Real assignment to linear-programming variables derived from the fan geometry. -/
noncomputable def P (ctx : LpGeoCtx) : LpPointX :=
  lpGeoPoint ctx.V ctx.E ctx.hfan ctx.g ctx.h ctx.gdata

theorem nonnegP (ctx : LpGeoCtx) : NonnegX ctx.P :=
  nonnegX_lpGeoPoint ctx.V ctx.E ctx.hfan ctx.g ctx.h ctx.gdata

theorem el_mem_elements (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ nodeIdx ctx.gdata) :
    el ctx.gdata i ∈ ctx.gdata.elements := by
  have hlt : i < ctx.gdata.elements.length := List.mem_range.mp hi
  unfold el
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact List.getElem_mem hlt

theorem h_el_mem_V (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ nodeIdx ctx.gdata) :
    ctx.h (el ctx.gdata i) ∈ ctx.V := by
  have h1 := ctx.el_mem_elements hi
  rw [Point.mem_elements] at h1
  exact (ctx.hiff _).mp ((List.mem_eraseDups).mpr h1)

theorem dr_mem_darts (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ dartIdx ctx.gdata) :
    dr ctx.gdata i ∈ listOfDarts ctx.L := by
  have hlt : i < ctx.gdata.darts.length := List.mem_range.mp hi
  have hm : dr ctx.gdata i ∈ ctx.gdata.darts := by
    unfold dr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  rwa [gdata, graphData_darts_eq] at hm

theorem dk_mem_darts (ctx : LpGeoCtx) {k i : Nat} (hi : i ∈ dartKIdx ctx.gdata k) :
    dk ctx.gdata k i ∈ listOfDarts ctx.L := by
  have hlt : i < (ctx.gdata.dartsK k).length := List.mem_range.mp hi
  have hm : dk ctx.gdata k i ∈ ctx.gdata.dartsK k := by
    unfold dk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  exact (mem_dartsK_spec ctx.hL hm).1

theorem g_mem_dart1 (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L) :
    ctx.g d ∈ dart1OfFan ctx.V ctx.E := by
  have hdH : d ∈ (hypermapOfList ctx.L ctx.hL).darts := List.mem_toFinset.mpr hd
  exact dartsTl_mem (Finset.mem_coe.mp (ctx.hgBij.mapsTo (Finset.mem_coe.mpr hdH)))

theorem g_mem_dartsTl (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L) :
    ctx.g d ∈ (hypermapOfFanTl ctx.V ctx.E ctx.hfan).darts :=
  mem_dartsTl (ctx.g_mem_dart1 hd)

theorem fFanPairExt_eq_faceMapTl (ctx : LpGeoCtx) :
    fFanPairExt 0 ctx.V ctx.E = ⇑(hypermapOfFanTl ctx.V ctx.E ctx.hfan).faceMap := by
  funext x
  by_cases hx : x ∈ dart1OfFan ctx.V ctx.E
  · rw [faceMapTl_apply hx]; simp [fFanPairExt, ite_eq_left hx]
  · have hnm : (hypermapOfFanTl ctx.V ctx.E ctx.hfan).faceMap x = x := by
      simp only [hypermapOfFanTl, hypermapOfFan, extendPerm, Equiv.ofBijective_apply]
      exact ite_eq_right (fun hmem => hx (by simpa using hmem))
    rw [hnm]; simp [fFanPairExt, ite_eq_right hx]

theorem g_nextDart (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L) :
    ctx.g (GraphData.nextDart ctx.gdata d) = fFanPairExt 0 ctx.V ctx.E (ctx.g d) := by
  have hdH : d ∈ (hypermapOfList ctx.L ctx.hL).darts := List.mem_toFinset.mpr hd
  rw [gdata, graphData_nextDart_eq_fList hd, ← faceMap_hypermapOfList ctx.L ctx.hL hdH,
      ← (ctx.hcomm d hdH).2.2, ← ctx.fFanPairExt_eq_faceMapTl]

theorem g_prevDart (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L) :
    ctx.g (GraphData.prevDart ctx.gdata d)
      = Function.invFun (fFanPairExt 0 ctx.V ctx.E) (ctx.g d) := by
  set p := GraphData.prevDart ctx.gdata d with hp_def
  have hp_mem : p ∈ listOfDarts ctx.L := by
    rw [hp_def, gdata, graphData_prevDart_eq_prevEl hd]
    exact mem_darts_of_mem_findFace ctx.L (prevEl_mem_of_mem ((dart_in_face ctx.L d).mpr hd))
  have hnext_p : GraphData.nextDart ctx.gdata p = d := by
    rw [gdata, graphData_nextDart_eq_fList hp_mem, hp_def, gdata, graphData_prevDart_eq_prevEl hd]
    exact fList_prev_inverse ctx.hL.1 hd
  have hfgp : fFanPairExt 0 ctx.V ctx.E (ctx.g p) = ctx.g d := by
    rw [← ctx.g_nextDart hp_mem, hnext_p]
  have hinj : Function.Injective (fFanPairExt 0 ctx.V ctx.E) := by
    rw [ctx.fFanPairExt_eq_faceMapTl]
    exact (hypermapOfFanTl ctx.V ctx.E ctx.hfan).faceMap.injective
  rw [← hfgp]
  exact (Function.leftInverse_invFun hinj (ctx.g p)).symm

/-! ## §3 Face & node orbit transport -/

theorem face_image_eq (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L) :
    ctx.g '' (hypermapOfList ctx.L ctx.hL).face d
      = (hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g d) := by
  have hdH : d ∈ (hypermapOfList ctx.L ctx.hL).darts := List.mem_toFinset.mpr hd
  have hiter : ∀ n : ℕ,
      (hypermapOfFanTl ctx.V ctx.E ctx.hfan).faceMap^[n] (ctx.g d)
        = ctx.g ((hypermapOfList ctx.L ctx.hL).faceMap^[n] d) ∧
      (hypermapOfList ctx.L ctx.hL).faceMap^[n] d ∈ (hypermapOfList ctx.L ctx.hL).darts := by
    intro n
    induction n with
    | zero => exact ⟨rfl, hdH⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1,
          (ctx.hcomm _ ih.2).2.2]
      refine ⟨rfl, ?_⟩
      have hdL : (hypermapOfList ctx.L ctx.hL).faceMap^[n] d ∈ listOfDarts ctx.L :=
        List.mem_toFinset.mp ih.2
      rw [faceMap_hypermapOfList ctx.L ctx.hL ih.2]
      exact List.mem_toFinset.mpr (fList_mem_darts ctx.hL.1 hdL)
  ext y
  constructor
  · rintro ⟨x, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, by simpa [Equiv.Perm.coe_pow] using (hiter n).1⟩
  · rintro ⟨n, rfl⟩
    exact ⟨(hypermapOfList ctx.L ctx.hL).faceMap^[n] d,
      ⟨n, by simp [Equiv.Perm.coe_pow]⟩,
      by simpa [Equiv.Perm.coe_pow] using (hiter n).1.symm⟩

theorem list_face_eq_findFaceDarts (ctx : LpGeoCtx) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts ctx.L) :
    (hypermapOfList ctx.L ctx.hL).face d = {x | x ∈ findFaceDarts ctx.L d} := by
  have hd_in : d ∈ findFaceDarts ctx.L d := (dart_in_face ctx.L d).mpr hd
  set s := findFaceDarts ctx.L d
  have hnod : s.Nodup := findFaceDarts_nodup ctx.hL.1 d
  have hpos : 0 < s.length := List.length_pos_of_mem hd_in
  have hstep : ∀ x ∈ s, (hypermapOfList ctx.L ctx.hL).faceMap x = nextEl s x := by
    intro x hx
    have hxH : x ∈ (hypermapOfList ctx.L ctx.hL).darts :=
      List.mem_toFinset.mpr (mem_darts_of_mem_findFace ctx.L hx)
    rw [faceMap_hypermapOfList ctx.L ctx.hL hxH]; unfold fList
    rw [findFaceDarts_congr_of_mem ctx.hL.1 hd hx]
  have hiter : ∀ n : ℕ,
      (hypermapOfList ctx.L ctx.hL).faceMap^[n] d
        = s.getD ((s.idxOf d + n) % s.length) d ∧
      (hypermapOfList ctx.L ctx.hL).faceMap^[n] d ∈ s := by
    intro n
    induction n with
    | zero =>
      have hilt : s.idxOf d < s.length := List.idxOf_lt_length_iff.mpr hd_in
      exact ⟨by simp [Nat.mod_eq_of_lt hilt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hilt, List.getElem_idxOf hilt], hd_in⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', hstep _ ih.2, nextEl_eq_getD ih.2]
      have hlt_n : (s.idxOf d + n) % s.length < s.length := Nat.mod_lt _ hpos
      have hidx_ih : s.idxOf ((hypermapOfList ctx.L ctx.hL).faceMap^[n] d)
          = (s.idxOf d + n) % s.length := by
        rw [ih.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_n, Option.getD_some]
        exact List.Nodup.idxOf_getElem hnod _ hlt_n
      have hmod : ((s.idxOf d + n) % s.length + 1) % s.length
          = (s.idxOf d + (n + 1)) % s.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hlt1 : (s.idxOf d + (n + 1)) % s.length < s.length := Nat.mod_lt _ hpos
      rw [hidx_ih, hmod, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1,
        Option.getD_some]
      exact ⟨by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1],
        List.getElem_mem hlt1⟩
  ext x
  constructor
  · rintro ⟨n, rfl⟩; simpa [Equiv.Perm.coe_pow] using (hiter n).2
  · intro hx
    have hxlt : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hx
    have hdlt : s.idxOf d < s.length := List.idxOf_lt_length_iff.mpr hd_in
    set n := (s.length + s.idxOf x - s.idxOf d) % s.length
    have hmod : (s.idxOf d + n) % s.length = s.idxOf x := by
      have h1 : (s.idxOf d + (s.length + s.idxOf x - s.idxOf d)) % s.length
          = (s.length + s.idxOf x) % s.length := by congr 1; omega
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1, Nat.add_mod_left, Nat.mod_eq_of_lt hxlt]
    refine ⟨n, ?_⟩
    change (hypermapOfList ctx.L ctx.hL).faceMap^[n] d = x
    rw [(hiter n).1, hmod, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hxlt,
        Option.getD_some, List.getElem_idxOf hxlt]

theorem lpFanFace_faceOf_eq (ctx : LpGeoCtx) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts ctx.L) :
    lpFanFace ctx.V ctx.E ctx.hfan ctx.g ctx.gdata (GraphData.faceOf ctx.gdata d)
      = (hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g d) := by
  unfold lpFanFace repDart
  set f := GraphData.listPairs (ctx.gdata.faces.getD (GraphData.faceOf ctx.gdata d) [])
  have hf_eq : f = findFaceDarts ctx.L d := by
    have h1 : f = pk ctx.gdata (GraphData.faceOf ctx.gdata d) := by
      unfold f; rw [graphData_listPairs_eq, gdata, pk_eq_listPairs_getD]
    rw [h1]; exact graphData_faceAt_eq_findFaceDarts hd
  have hpos : 0 < f.length :=
    List.length_pos_of_ne_nil (hf_eq ▸ List.ne_nil_of_mem ((dart_in_face ctx.L d).mpr hd))
  have hrep_mem : f.getD 0 (0, 0) ∈ findFaceDarts ctx.L d := by
    rw [← hf_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
    exact List.getElem_mem hpos
  have hrep_L : f.getD 0 (0, 0) ∈ listOfDarts ctx.L :=
    mem_darts_of_mem_findFace ctx.L hrep_mem
  have hsame : (hypermapOfList ctx.L ctx.hL).face (f.getD 0 (0, 0))
      = (hypermapOfList ctx.L ctx.hL).face d := by
    rw [ctx.list_face_eq_findFaceDarts hrep_L, ctx.list_face_eq_findFaceDarts hd,
        findFaceDarts_congr_of_mem ctx.hL.1 hd hrep_mem]
  rw [← ctx.face_image_eq hrep_L, hsame, ctx.face_image_eq hd]

theorem g_dk_mem_dartsK (ctx : LpGeoCtx) {k i : Nat}
    (hi : i ∈ dartKIdx ctx.gdata k) :
    ctx.g (dk ctx.gdata k i) ∈ dartsK k (hypermapOfFanTl ctx.V ctx.E ctx.hfan) := by
  have hlt : i < (ctx.gdata.dartsK k).length := List.mem_range.mp hi
  have hm : dk ctx.gdata k i ∈ ctx.gdata.dartsK k := by
    unfold dk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  obtain ⟨hdL, hlen⟩ := mem_dartsK_spec ctx.hL hm
  refine ⟨ctx.g_mem_dartsTl hdL, ?_⟩
  rw [← ctx.face_image_eq hdL, ctx.list_face_eq_findFaceDarts hdL]
  have hinj : Set.InjOn ctx.g {x | x ∈ findFaceDarts ctx.L (dk ctx.gdata k i)} := fun a ha b hb =>
    ctx.hgBij.injOn
      (Finset.mem_coe.mpr (List.mem_toFinset.mpr (mem_darts_of_mem_findFace ctx.L ha)))
      (Finset.mem_coe.mpr (List.mem_toFinset.mpr (mem_darts_of_mem_findFace ctx.L hb)))
  rw [hinj.ncard_image]
  have hcoe : ({x | x ∈ findFaceDarts ctx.L (dk ctx.gdata k i)} : Set (ℕ × ℕ))
      = ↑(findFaceDarts ctx.L (dk ctx.gdata k i)).toFinset := by ext x; simp
  rw [hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup (findFaceDarts_nodup ctx.hL.1 _),
    hlen]

end LpGeoCtx


end Kepler.Text.LP.GeoCore.Bridge
