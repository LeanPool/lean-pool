/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.DenseCore.SoundPack
public import LeanPool.Kepler.LP.DenseCore.CheckerSoundCache
public import LeanPool.Kepler.LP.DenseCore.SplitMixed
public import LeanPool.Kepler.LP.M25.Fleet.M25PathStateSound
public import LeanPool.Kepler.LP.M25.Fleet.M25CheckSoundM3Geo

/-!
# Sound Cache

Kepler.Text.LP.DenseCore.SoundState — Semantic bridge for `DenseCore.Core`:
  - `toM25PS` zero-overhead equivalence to `M25.Fleet.Sound.PathStateValid`
  - `denseVal`, `DenseCacheValid`, `buildDenseCache_sound` (with all 14 alias equalities)
  - `DenseDynValid` & preservation across all 7 dynamic split types
  - `autoCloseBounds_geo_sound` (full geometric scalar-bound closing in O(nVars))

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/

@[expose] public section


namespace Kepler.Text.LP.DenseCore.Sound

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs listOfDarts findFaceDarts prevEl nextEl fList GoodList)
open Kepler.Graphs (fgraph)
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.RealConst
open Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge
open Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.TreeOKR2F
open Kepler.Text.LP.GeoCore.SplitTauPent
open Kepler.Text.LP.DenseCore.SplitMixed
open Kepler.Text.LP.DenseCore.Core
open Kepler.Text.LP.M25.Fleet.Sound (PathStateValid pathStateValid_root pathStateValid_stepQuad
  pathStateValid_stepPent
  mSatRX_tau_hi_gen mSatRX_edges_le3_gen)

/-! ## §1 Zero-Overhead `toM25PS` Equivalence to `M25.Fleet.Core.PathState` -/

/-- Interpret the dense face state as an M25 geometric split state. -/
def toM25PS (fs : DenseFaceState) : Kepler.Text.LP.M25.Fleet.Core.PathState :=
  ⟨fs.faces, fs.oldFlags, fs.flatEdges, fs.supEdges, fs.ge3Pairs, fs.geS8Pairs, fs.quad23s⟩

private theorem rot1_eq_m3 (f : List Nat) : rot1 f = Kepler.Text.LP.M3.Core.rot1 f := by
  cases f <;> rfl

private theorem listPairs_eq_m3 (f : List Nat) :
    Core.listPairs f = Kepler.Text.LP.M3.Core.listPairs f := by
  unfold Core.listPairs Kepler.Text.LP.M3.Core.listPairs; rw [rot1_eq_m3]

private theorem listPairs_eq_gd (f : List Nat) :
    Core.listPairs f = GraphData.listPairs f := by
  unfold Core.listPairs GraphData.listPairs
  cases f <;> rfl

private theorem pairEq_eq_m25 (a b : Nat × Nat) :
    Core.pairEq a b = Kepler.Text.LP.M25.Fleet.Core.pairEq a b := rfl

private theorem uPairEq_eq_m25 (a b : Nat × Nat) :
    Core.uPairEq a b = Kepler.Text.LP.M25.Fleet.Core.upairEq a b := rfl

theorem inPairs_eq_m25 (ps : List (Nat × Nat)) (d : Nat × Nat) :
    Core.inPairs ps d = Kepler.Text.LP.M25.Fleet.Core.inPairs ps d := rfl

private theorem inDarts_eq_m25 (ds : List (Nat × Nat)) (d : Nat × Nat) :
    Core.inDarts ds d = Kepler.Text.LP.M25.Fleet.Core.inDarts ds d := rfl

private theorem idxOfDartAux_eq_m25 (d : Nat × Nat) (i : Nat) (s : List (Nat × Nat)) :
    Core.idxOfDartAux d i s = Kepler.Text.LP.M25.Fleet.Core.idxOfDartAux d i s := by
  induction s generalizing i with
  | nil => rfl
  | cons x xs ih =>
    unfold Core.idxOfDartAux Kepler.Text.LP.M25.Fleet.Core.idxOfDartAux
    rw [pairEq_eq_m25, ih]

private theorem listOfDartsCore_eq_m25 (L : List (List Nat)) :
    Core.listOfDartsCore L = Kepler.Text.LP.M25.Fleet.Core.listOfDartsCore L := by
  unfold Core.listOfDartsCore Kepler.Text.LP.M25.Fleet.Core.listOfDartsCore
  congr 1

private theorem findFaceDartsCore_eq_m25 (L : List (List Nat)) (d : Nat × Nat) :
    Core.findFaceDartsCore L d = Kepler.Text.LP.M25.Fleet.Core.findFaceDartsCore L d := by
  unfold Core.findFaceDartsCore Kepler.Text.LP.M25.Fleet.Core.findFaceDartsCore
  rw [listPairs_eq_m3]
  congr 1

private theorem prevElCore_eq_m25 (s : List (Nat × Nat)) (x : Nat × Nat) :
    Core.prevElCore s x = Kepler.Text.LP.M25.Fleet.Core.prevElCore s x := by
  unfold Core.prevElCore Kepler.Text.LP.M25.Fleet.Core.prevElCore
  rw [inDarts_eq_m25, idxOfDartAux_eq_m25]

private theorem nextElCore_eq_m25 (s : List (Nat × Nat)) (x : Nat × Nat) :
    Core.nextElCore s x = Kepler.Text.LP.M25.Fleet.Core.nextElCore s x := by
  unfold Core.nextElCore Kepler.Text.LP.M25.Fleet.Core.nextElCore
  rw [idxOfDartAux_eq_m25]

private theorem fListCore_eq_m25 (L : List (List Nat)) (d : Nat × Nat) :
    Core.fListCore L d = Kepler.Text.LP.M25.Fleet.Core.fListCore L d := by
  unfold Core.fListCore Kepler.Text.LP.M25.Fleet.Core.fListCore
  rw [findFaceDartsCore_eq_m25, nextElCore_eq_m25]

private theorem u2rotLCore_eq_m25 (l : List Nat) (k : Nat) :
    Core.u2rotLCore l k = Kepler.Text.LP.M25.Fleet.Core.u2rotLCore l k := by
  cases l <;> rfl

private theorem u2splitFacesAtCore_eq_m25 (L : List (List Nat)) (d : Nat × Nat) :
    Core.u2splitFacesAtCore L d = Kepler.Text.LP.M25.Fleet.Core.u2splitFacesAtCore L d := by
  induction L with
  | nil => rfl
  | cons f rest ih =>
    unfold Core.u2splitFacesAtCore Kepler.Text.LP.M25.Fleet.Core.u2splitFacesAtCore
    dsimp only
    rw [listPairs_eq_m3, inDarts_eq_m25, idxOfDartAux_eq_m25, u2rotLCore_eq_m25, ih]

private theorem splitOldFlagsCore_eq_m25 (L : List (List Nat)) (o : List Bool) (d : Nat × Nat) :
    Core.splitOldFlagsCore L o d = Kepler.Text.LP.M25.Fleet.Core.splitOldFlagsCore L o d := by
  induction L generalizing o with
  | nil => rfl
  | cons f rest ih =>
    cases o with
    | nil => rfl
    | cons b bs =>
      unfold Core.splitOldFlagsCore Kepler.Text.LP.M25.Fleet.Core.splitOldFlagsCore
      dsimp only
      rw [listPairs_eq_m3, inDarts_eq_m25, ih]

private theorem isOldFaceAtDart_eq_m25 (fs : DenseFaceState) (d : Nat × Nat) :
    Core.isOldFaceAtDart fs d = Kepler.Text.LP.M25.Fleet.Core.isOldFaceAtDart (toM25PS fs) d := by
  unfold Core.isOldFaceAtDart Kepler.Text.LP.M25.Fleet.Core.isOldFaceAtDart
  change Core.isOldFaceAtDart.go d fs.faces fs.oldFlags =
    Kepler.Text.LP.M25.Fleet.Core.isOldFaceAtDart.go d fs.faces fs.oldFlags
  generalize fs.faces = L; generalize fs.oldFlags = o
  induction L generalizing o with
  | nil => rfl
  | cons f rest ih =>
    cases o with
    | nil => rfl
    | cons b bs =>
      unfold Core.isOldFaceAtDart.go Kepler.Text.LP.M25.Fleet.Core.isOldFaceAtDart.go
      rw [listPairs_eq_m3, inDarts_eq_m25, ih]

theorem edgeClass_eq_m25 (fs : DenseFaceState) (d : Nat × Nat) :
    Core.edgeClass fs d = Kepler.Text.LP.M25.Fleet.Core.edgeClass (toM25PS fs) d := rfl

theorem isQuad23Diag_eq_m25 (fs : DenseFaceState) (d : Nat × Nat) :
    Core.isQuad23Diag fs d = Kepler.Text.LP.M25.Fleet.Core.isQuad23Diag (toM25PS fs) d := rfl

theorem isQuad23Apex_eq_m25 (fs : DenseFaceState) (d nextD : Nat × Nat) :
    Core.isQuad23Apex fs d nextD = Kepler.Text.LP.M25.Fleet.Core.isQuad23Apex (toM25PS fs) d nextD
      := rfl

theorem isQuad4Face_eq_m25 (fs : DenseFaceState) (f : List Nat) :
    Core.isQuad4Face fs f = Kepler.Text.LP.M25.Fleet.Core.isQuad4Face (toM25PS fs) f := rfl

theorem isPent0Face_eq_m25 (fs : DenseFaceState) (f : List Nat) :
    Core.isPent0Face fs f = Kepler.Text.LP.M25.Fleet.Core.isPent0Face (toM25PS fs) f := rfl

theorem isPent1Face_eq_m25 (fs : DenseFaceState) (d prevD nextD : Nat × Nat) (f : List Nat)
    (di : Kepler.Text.LP.M3.Core.DartInfo) (hp : di.prevD = prevD) (hn : di.nextD = nextD) :
    Core.isPent1Face fs d prevD nextD f =
      Kepler.Text.LP.M25.Fleet.Core.isPent1Face (toM25PS fs) d di f := by
  subst hp; subst hn; rfl

theorem toM25PS_root (faces : List (List Nat)) :
    toM25PS (DenseFaceState.root faces) = Kepler.Text.LP.M25.Fleet.Core.PathState.root faces := rfl

theorem toM25PS_stepQuad (fs : DenseFaceState) (v0 v1 v2 v3 kid : Nat) :
    toM25PS (fs.stepQuad v0 v1 v2 v3 kid) = (toM25PS fs).stepQuad v0 v1 v2 v3 kid := by
  unfold DenseFaceState.stepQuad Kepler.Text.LP.M25.Fleet.Core.PathState.stepQuad toM25PS
  cases kid with
  | zero => simp [u2splitFacesAtCore_eq_m25, splitOldFlagsCore_eq_m25]
  | succ k => cases k with
    | zero => simp [u2splitFacesAtCore_eq_m25, splitOldFlagsCore_eq_m25]
    | succ k => cases k with
      | zero => simp [u2splitFacesAtCore_eq_m25, splitOldFlagsCore_eq_m25]
      | succ k => cases k with
        | zero => simp [u2splitFacesAtCore_eq_m25, splitOldFlagsCore_eq_m25]
        | succ _ => rfl

theorem toM25PS_stepPent (fs : DenseFaceState) (v0 v1 v2 v3 v4 kid : Nat) :
    toM25PS (fs.stepPent v0 v1 v2 v3 v4 kid) = (toM25PS fs).stepPent v0 v1 v2 v3 v4 kid := by
  unfold DenseFaceState.stepPent Kepler.Text.LP.M25.Fleet.Core.PathState.stepPent toM25PS
  match kid with
  | 0 => rfl
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
    simp [u2splitFacesAtCore_eq_m25, splitOldFlagsCore_eq_m25]
  | _ + 10 =>
    simp [u2splitFacesAtCore_eq_m25, splitOldFlagsCore_eq_m25]

theorem checkQuadNode_eq_m25 (fs : DenseFaceState) (v0 v1 v2 v3 : Nat) :
    Core.checkQuadNode fs v0 v1 v2 v3 =
      Kepler.Text.LP.M25.Fleet.Core.checkQuadNode (toM25PS fs) v0 v1 v2 v3 := by
  unfold Core.checkQuadNode Kepler.Text.LP.M25.Fleet.Core.checkQuadNode
  simp only [listOfDartsCore_eq_m25, findFaceDartsCore_eq_m25, inDarts_eq_m25,
    prevElCore_eq_m25, fListCore_eq_m25, isOldFaceAtDart_eq_m25, pairEq_eq_m25, toM25PS]

theorem checkPentCut2_eq_m25 (L : List (List Nat)) (d1 d2 p1 p2 p3 : Nat × Nat) :
    Core.checkPentCut2 L d1 d2 p1 p2 p3 =
      Kepler.Text.LP.M25.Fleet.Core.checkPentCut2 L d1 d2 p1 p2 p3 := by
  unfold Core.checkPentCut2 Kepler.Text.LP.M25.Fleet.Core.checkPentCut2
  simp only [u2splitFacesAtCore_eq_m25, findFaceDartsCore_eq_m25, listOfDartsCore_eq_m25,
    inDarts_eq_m25, prevElCore_eq_m25, pairEq_eq_m25]

theorem checkPentNode_eq_m25 (fs : DenseFaceState) (v0 v1 v2 v3 v4 : Nat) :
    Core.checkPentNode fs v0 v1 v2 v3 v4 =
      Kepler.Text.LP.M25.Fleet.Core.checkPentNode (toM25PS fs) v0 v1 v2 v3 v4 := by
  unfold Core.checkPentNode Kepler.Text.LP.M25.Fleet.Core.checkPentNode
  simp only [listOfDartsCore_eq_m25, findFaceDartsCore_eq_m25, inDarts_eq_m25,
    prevElCore_eq_m25, checkPentCut2_eq_m25, isOldFaceAtDart_eq_m25, pairEq_eq_m25, toM25PS]

/-! ## §2 `denseVal` & 14 Canonical Alias Equalities on `LpGeoState` -/

/-- Semantic valuation of dense variable index `id ∈ [0, dgc.nVars)` on `st`. -/
noncomputable def denseVal (st : LpGeoState) (dgc : DenseGraphCache) (id : Nat) : ℝ :=
  if id < dgc.nE then st.ctx.P (.inl (.yn (dgc.elems.getD id 0)))
  else if id < dgc.baseRho then st.ctx.P (.inl (.ln (dgc.elems.getD (id - dgc.baseLn) 0)))
  else if id < dgc.baseYe then st.ctx.P (.inl (.rho (dgc.elems.getD (id - dgc.baseRho) 0)))
  else if id < dgc.baseSol then
    let e := dgc.edges.getD (id - dgc.baseYe) (0, 0)
    dist (st.ctx.h e.1) (st.ctx.h e.2)
  else if id < dgc.baseTau then st.ctx.P (.inl (.sol (id - dgc.baseSol)))
  else if id < dgc.baseAz then st.ctx.P (.inl (.tau (id - dgc.baseTau)))
  else if id < dgc.baseRh then st.ctx.P (.inl (.azim (dr st.ctx.gdata (id - dgc.baseAz))))
  else if id < dgc.nVars then st.ctx.P (.inl (.rhazim (dr st.ctx.gdata (id - dgc.baseRh))))
  else 0

theorem dart_alias_eqs (st : LpGeoState) {d : Nat × Nat} (hd : d ∈ listOfDarts st.ctx.L) :
    st.ctx.P (.inl (.y1 d)) = st.ctx.P (.inl (.yn d.1)) ∧
    st.ctx.P (.inl (.y2 d)) = st.ctx.P (.inl (.yn d.2)) ∧
    st.ctx.P (.inl (.y3 d)) = st.ctx.P (.inl (.yn (st.ctx.gdata.prevDart d).1)) ∧
    st.ctx.P (.inl (.y4 d)) = dist (st.ctx.h (st.ctx.gdata.nextDart d).1) (st.ctx.h
      (st.ctx.gdata.nextDart d).2) ∧
    st.ctx.P (.inl (.y5 d)) = dist (st.ctx.h (st.ctx.gdata.prevDart d).1) (st.ctx.h
      (st.ctx.gdata.prevDart d).2) ∧
    st.ctx.P (.inl (.y6 d)) = dist (st.ctx.h d.1) (st.ctx.h d.2) ∧
    st.ctx.P (.azim2 d) = st.ctx.P (.inl (.azim (st.ctx.gdata.nextDart d))) ∧
    st.ctx.P (.azim3 d) = st.ctx.P (.inl (.azim (st.ctx.gdata.prevDart d))) ∧
    st.ctx.P (.rhazim2 d) = st.ctx.P (.inl (.rhazim (st.ctx.gdata.nextDart d))) ∧
    st.ctx.P (.rhazim3 d) = st.ctx.P (.inl (.rhazim (st.ctx.gdata.prevDart d))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change y1Fan (st.ctx.g d) = lpynFan (st.ctx.h d.1)
    unfold y1Fan lpynFan
    rw [st.ctx.hgdec]
  · change y2Fan (st.ctx.g d) = lpynFan (st.ctx.h d.2)
    unfold y2Fan lpynFan
    rw [st.ctx.hgdec]
  · change y3Fan st.ctx.V st.ctx.E (st.ctx.g d) = lpynFan (st.ctx.h (st.ctx.gdata.prevDart d).1)
    unfold y3Fan lpynFan; rw [← st.ctx.g_prevDart hd, st.ctx.hgdec]
  · change y4Fan st.ctx.V st.ctx.E (st.ctx.g d) = _
    unfold y4Fan; rw [← st.ctx.g_nextDart hd, st.ctx.hgdec]
  · change y5Fan st.ctx.V st.ctx.E (st.ctx.g d) = _
    unfold y5Fan; rw [← st.ctx.g_prevDart hd, st.ctx.hgdec]
  · change y6Fan (st.ctx.g d) = _
    unfold y6Fan
    rw [st.ctx.hgdec]
  · change lpazim2Fan st.ctx.V st.ctx.E (st.ctx.g d) =
    azimDart st.ctx.V st.ctx.E (st.ctx.g (st.ctx.gdata.nextDart d))
    unfold lpazim2Fan; rw [← st.ctx.g_nextDart hd]
  · change lpazim3Fan st.ctx.V st.ctx.E (st.ctx.g d) =
    azimDart st.ctx.V st.ctx.E (st.ctx.g (st.ctx.gdata.prevDart d))
    unfold lpazim3Fan; rw [← st.ctx.g_prevDart hd]
  · change lprhazim2Fan st.ctx.V st.ctx.E (st.ctx.g d) =
    lprhazimFan st.ctx.V st.ctx.E (st.ctx.g (st.ctx.gdata.nextDart d))
    unfold lprhazim2Fan; rw [← st.ctx.g_nextDart hd]
  · change lprhazim3Fan st.ctx.V st.ctx.E (st.ctx.g d) =
    lprhazimFan st.ctx.V st.ctx.E (st.ctx.g (st.ctx.gdata.prevDart d))
    unfold lprhazim3Fan; rw [← st.ctx.g_prevDart hd]

theorem dart_next_prev_mem' (st : LpGeoState) {d : Nat × Nat} (hd : d ∈ listOfDarts st.ctx.L) :
    st.ctx.gdata.nextDart d ∈ listOfDarts st.ctx.L ∧
    st.ctx.gdata.prevDart d ∈ listOfDarts st.ctx.L := by
  obtain ⟨ps', hps', hdm⟩ := List.mem_flatten.mp hd
  obtain ⟨fL, hfL, rfl⟩ := List.mem_map.mp hps'
  have hff := Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL hdm
  constructor
  · change ({ faces := st.ctx.L } : GraphData).nextDart d ∈ listOfDarts st.ctx.L
    rw [graphData_nextDart_eq_fList hd]
    exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL, by
      rw [fList, hff]
      exact nextEl_mem_of_mem hdm⟩
  · change ({ faces := st.ctx.L } : GraphData).prevDart d ∈ listOfDarts st.ctx.L
    rw [graphData_prevDart_eq_prevEl hd]
    exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL, by
      rw [hff]
      exact prevEl_mem_of_mem hdm⟩

theorem dart_opp_mem' (st : LpGeoState) {d : Nat × Nat} (hd : d ∈ listOfDarts st.ctx.L) :
    oppDart d ∈ listOfDarts st.ctx.L :=
  st.ctx.hL.2.2 d hd

theorem nextDart_prevDart_eq (g : GraphData) (hnd : g.darts.Nodup) {d : Nat × Nat} (hd : d ∈
  g.darts) :
    g.nextDart (g.prevDart d) = d := by
  obtain ⟨ps, hps, hdm⟩ := List.mem_flatten.mp hd
  obtain ⟨fi, hfi, rfl⟩ := List.getElem_of_mem hps
  have hnd_pl : (g.pairLists[fi]).Nodup := (List.nodup_flatten.mp hnd).1 _ (List.getElem_mem hfi)
  obtain ⟨pos, hpos, hdeq⟩ := List.getElem_of_mem hdm
  have hfo : ∀ x ∈ g.pairLists[fi], g.faceOf x = fi := by
    intro x hx
    unfold GraphData.faceOf
    have hfind : g.pairLists.findIdx? (fun f => f.contains x) = some fi := by
      rw [List.findIdx?_eq_some_iff_getElem]
      refine ⟨hfi, List.contains_iff_mem.mpr hx, fun j hj => ?_⟩
      by_contra hne
      have ht : g.pairLists[j].contains x = true := by cases hc : g.pairLists[j].contains x <;>
        simp_all
      have hpw := (List.nodup_flatten.mp hnd).2
      have hdisj := List.pairwise_iff_getElem.mp hpw j fi (Nat.lt_trans hj hfi) hfi hj
      exact hdisj (List.contains_iff_mem.mp ht) hx
    rw [hfind]; rfl
  have hgetD : g.pairLists.getD fi [] = g.pairLists[fi] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi, Option.getD_some]
  have hlen_pos : 0 < g.pairLists[fi].length := by omega
  have hpos_d : g.posInFace d = pos := by
    unfold GraphData.posInFace; rw [hfo d hdm, hgetD, ← hdeq]
    exact List.Nodup.idxOf_getElem hnd_pl pos hpos
  set prevPos := (pos + g.pairLists[fi].length - 1) % g.pairLists[fi].length
  have hprev_lt : prevPos < g.pairLists[fi].length := Nat.mod_lt _ hlen_pos
  have hprev_eq : g.prevDart d = g.pairLists[fi][prevPos] := by
    unfold GraphData.prevDart; dsimp only; rw [hfo d hdm, hgetD, hpos_d]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hprev_lt, Option.getD_some]
  have hprev_mem : g.prevDart d ∈ g.pairLists[fi] := hprev_eq ▸ List.getElem_mem hprev_lt
  have hpos_prev : g.posInFace (g.prevDart d) = prevPos := by
    unfold GraphData.posInFace; rw [hfo _ hprev_mem, hgetD, hprev_eq]
    exact List.Nodup.idxOf_getElem hnd_pl prevPos hprev_lt
  unfold GraphData.nextDart; dsimp only; rw [hfo _ hprev_mem, hgetD, hpos_prev]
  have hwrap : (prevPos + 1) % g.pairLists[fi].length = pos := by
    change ((pos + g.pairLists[fi].length - 1) % g.pairLists[fi].length + 1) %
      g.pairLists[fi].length = pos
    rw [Nat.mod_add_mod]
    have : pos + g.pairLists[fi].length - 1 + 1 = pos + g.pairLists[fi].length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hpos]
  rw [hwrap, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some, hdeq]

/-! ## §3 `DenseCacheValid` & `buildDenseCache_sound` -/

/-- Correctness of the dense cache's node entries and their valuation indices. -/
abbrev CacheNodeInfoValid (st : LpGeoState) (dgc : DenseGraphCache) : Prop :=
  ∀ (i : Nat) (_hi : i < dgc.nE),
  let ni := dgc.nodeInfoTree.getD 2 i defaultNodeInfo
  let v := el st.ctx.gdata i
  ni.v = v ∧ ni.ynId < dgc.nVars ∧ ni.lnId < dgc.nVars ∧ ni.rhoId < dgc.nVars ∧
  denseVal st dgc ni.ynId = st.ctx.P (.inl (.yn v)) ∧
  denseVal st dgc ni.lnId = st.ctx.P (.inl (.ln v)) ∧
  denseVal st dgc ni.rhoId = st.ctx.P (.inl (.rho v)) ∧
  (∀ k ∈ ni.azimIds, k < dgc.nVars) ∧
  (∀ k ∈ ni.rhazimIds, k < dgc.nVars) ∧
  (ni.azimIds.map (denseVal st dgc)).sum = ((st.ctx.gdata.nodeDarts v).map (fun d => st.ctx.P
    (.inl (.azim d)))).sum ∧
  (ni.rhazimIds.map (denseVal st dgc)).sum = ((st.ctx.gdata.nodeDarts v).map (fun d => st.ctx.P
    (.inl (.rhazim d)))).sum

/-- Correctness of the dense cache's face entries and their valuation indices. -/
abbrev CacheFaceInfoValid (st : LpGeoState) (fs : DenseFaceState)
    (dgc : DenseGraphCache) : Prop :=
  ∀ (i : Nat) (_hi : i < dgc.nF),
  let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
  fi.flen = (st.ctx.gdata.faces.getD i []).length ∧
  fi.isOld = fs.oldFlags.getD i false ∧
  fi.solId < dgc.nVars ∧ fi.tauId < dgc.nVars ∧
  denseVal st dgc fi.solId = st.ctx.P (.inl (.sol i)) ∧
  denseVal st dgc fi.tauId = st.ctx.P (.inl (.tau i)) ∧
  (∀ k ∈ fi.azimIds, k < dgc.nVars) ∧
  (∀ k ∈ fi.rhazimIds, k < dgc.nVars) ∧
  (fi.azimIds.map (denseVal st dgc)).sum = ((pk st.ctx.gdata i).map (fun d => st.ctx.P (.inl
    (.azim d)))).sum ∧
  (fi.rhazimIds.map (denseVal st dgc)).sum = ((pk st.ctx.gdata i).map (fun d => st.ctx.P (.inl
    (.rhazim d)))).sum

/-- Correctness of the dense cache's dart entries and their valuation indices. -/
abbrev CacheDartInfoValid (st : LpGeoState) (fs : DenseFaceState)
    (dgc : DenseGraphCache) : Prop :=
  ∀ (i : Nat) (_hi : i < dgc.nD),
  let di := dgc.dartInfoTree.getD 3 i defaultDartInfo
  let d := dr st.ctx.gdata i
  di.d = d ∧ di.fi = st.ctx.gdata.faceOf d ∧ di.isOld = fs.oldFlags.getD di.fi false ∧
  di.v1 = d.1 ∧ di.v1 < 32 ∧
  di.y1Id < dgc.nVars ∧ di.y2Id < dgc.nVars ∧ di.y3Id < dgc.nVars ∧
  di.y5Id < dgc.nVars ∧ di.y6Id < dgc.nVars ∧ di.azId < dgc.nVars ∧ di.rhId < dgc.nVars ∧
  denseVal st dgc di.y1Id = st.ctx.P (.inl (.y1 d)) ∧
  denseVal st dgc di.y2Id = st.ctx.P (.inl (.y2 d)) ∧
  denseVal st dgc di.y3Id = st.ctx.P (.inl (.y3 d)) ∧
  denseVal st dgc di.y5Id = st.ctx.P (.inl (.y5 d)) ∧
  denseVal st dgc di.y6Id = st.ctx.P (.inl (.y6 d)) ∧
  denseVal st dgc di.azId = st.ctx.P (.inl (.azim d)) ∧
  denseVal st dgc di.rhId = st.ctx.P (.inl (.rhazim d)) ∧
  di.e5Cls = Core.edgeClass fs (st.ctx.gdata.prevDart d) ∧
  di.e6Cls = Core.edgeClass fs d ∧
  di.diagGeS8 = Core.inPairs fs.geS8Pairs (d.2, (st.ctx.gdata.prevDart d).1) ∧
  di.flen = (st.ctx.gdata.faces.getD di.fi []).length

/-- Correctness of the dense cache's entries for darts in triangular faces. -/
abbrev CacheTriangleDartValid (st : LpGeoState) (fs : DenseFaceState)
    (dgc : DenseGraphCache) : Prop :=
  ∀ (i : Nat) (_hi : i < dgc.nD3),
  let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
  let d := dk st.ctx.gdata 3 i
  let nxt := st.ctx.gdata.nextDart d
  let prv := st.ctx.gdata.prevDart d
  let oppNxt := st.ctx.gdata.nextDart (oppDart d)
  let yapex := st.ctx.gdata.prevDart (oppDart nxt)
  d3.fi = st.ctx.gdata.faceOf d ∧ d3.fi < dgc.nF ∧
  d3.isOld = fs.oldFlags.getD d3.fi false ∧
  d3.v1 = d.1 ∧ d3.v2 = d.2 ∧ d3.v3 = prv.1 ∧
  d3.v1 < 32 ∧ d3.v2 < 32 ∧ d3.v3 < 32 ∧
  d3.e4i < dgc.nEd ∧ d3.e5i < dgc.nEd ∧ d3.e6i < dgc.nEd ∧
  (let e := dgc.edges.getD d3.e4i (0, 0); (e.1 = nxt.1 ∧ e.2 = nxt.2) ∨ (e.1 = nxt.2 ∧ e.2 =
    nxt.1)) ∧
  (let e := dgc.edges.getD d3.e5i (0, 0); (e.1 = prv.1 ∧ e.2 = prv.2) ∨ (e.1 = prv.2 ∧ e.2 =
    prv.1)) ∧
  (let e := dgc.edges.getD d3.e6i (0, 0); (e.1 = d.1 ∧ e.2 = d.2) ∨ (e.1 = d.2 ∧ e.2 = d.1)) ∧
  d3.e4Cls = Core.edgeClass fs nxt ∧ d3.e5Cls = Core.edgeClass fs prv ∧ d3.e6Cls = Core.edgeClass
    fs d ∧
  d3.y1Id < dgc.nVars ∧ d3.y2Id < dgc.nVars ∧ d3.y3Id < dgc.nVars ∧
  d3.y4Id < dgc.nVars ∧ d3.y5Id < dgc.nVars ∧ d3.y6Id < dgc.nVars ∧
  d3.az1Id < dgc.nVars ∧ d3.az2Id < dgc.nVars ∧ d3.az3Id < dgc.nVars ∧
  d3.rh1Id < dgc.nVars ∧ d3.rh2Id < dgc.nVars ∧ d3.rh3Id < dgc.nVars ∧
  d3.solId < dgc.nVars ∧ d3.tauId < dgc.nVars ∧
  d3.oppNextY2Id < dgc.nVars ∧ d3.oppNextY6Id < dgc.nVars ∧ d3.oppNextAzId < dgc.nVars ∧
  d3.yapexY5Id < dgc.nVars ∧ d3.yapexY6Id < dgc.nVars ∧
  denseVal st dgc d3.y1Id = st.ctx.P (.inl (.y1 d)) ∧
  denseVal st dgc d3.y2Id = st.ctx.P (.inl (.y2 d)) ∧
  denseVal st dgc d3.y3Id = st.ctx.P (.inl (.y3 d)) ∧
  denseVal st dgc d3.y4Id = st.ctx.P (.inl (.y4 d)) ∧
  denseVal st dgc d3.y5Id = st.ctx.P (.inl (.y5 d)) ∧
  denseVal st dgc d3.y6Id = st.ctx.P (.inl (.y6 d)) ∧
  denseVal st dgc d3.y6Id = st.ctx.P (.inl (.y4 prv)) ∧
  denseVal st dgc d3.az1Id = st.ctx.P (.inl (.azim d)) ∧
  denseVal st dgc d3.az2Id = st.ctx.P (.azim2 d) ∧
  denseVal st dgc d3.az3Id = st.ctx.P (.azim3 d) ∧
  denseVal st dgc d3.rh1Id = st.ctx.P (.inl (.rhazim d)) ∧
  denseVal st dgc d3.rh2Id = st.ctx.P (.rhazim2 d) ∧
  denseVal st dgc d3.rh3Id = st.ctx.P (.rhazim3 d) ∧
  denseVal st dgc d3.solId = st.ctx.P (.inl (.sol (st.ctx.gdata.faceOf d))) ∧
  denseVal st dgc d3.tauId = st.ctx.P (.inl (.tau (st.ctx.gdata.faceOf d))) ∧
  denseVal st dgc d3.oppNextY2Id = st.ctx.P (.inl (.y2 oppNxt)) ∧
  denseVal st dgc d3.oppNextY6Id = st.ctx.P (.inl (.y6 oppNxt)) ∧
  denseVal st dgc d3.oppNextAzId = st.ctx.P (.inl (.azim oppNxt)) ∧
  denseVal st dgc d3.yapexY5Id = st.ctx.P (.inl (.y5 yapex)) ∧
  denseVal st dgc d3.yapexY6Id = st.ctx.P (.inl (.y6 yapex)) ∧
  d3.isQuad23Diag = Core.isQuad23Diag fs d ∧
  d3.isQuad23Apex = Core.isQuad23Apex fs d nxt

/-- Correctness of the dense cache's entries for darts in quadrilateral faces. -/
abbrev CacheQuadrilateralDartValid (st : LpGeoState) (fs : DenseFaceState)
    (dgc : DenseGraphCache) : Prop :=
  ∀ (i : Nat) (_hi : i < dgc.nD4),
  let d4 := dgc.dk4Tree.getD 3 i defaultD4Info
  let d := dk st.ctx.gdata 4 i
  let nxt := st.ctx.gdata.nextDart d
  let prv := st.ctx.gdata.prevDart d
  d4.fi = st.ctx.gdata.faceOf d ∧ d4.fi < dgc.nF ∧
  d4.isOld = fs.oldFlags.getD d4.fi false ∧
  d4.y1Id < dgc.nVars ∧ d4.y2Id < dgc.nVars ∧ d4.y3Id < dgc.nVars ∧
  d4.y5Id < dgc.nVars ∧ d4.y6Id < dgc.nVars ∧
  d4.y5PrevId < dgc.nVars ∧ d4.y6PrevId < dgc.nVars ∧
  d4.y5NextId < dgc.nVars ∧ d4.y6NextId < dgc.nVars ∧
  d4.azId < dgc.nVars ∧ d4.tauId < dgc.nVars ∧
  denseVal st dgc d4.y1Id = st.ctx.P (.inl (.y1 d)) ∧
  denseVal st dgc d4.y2Id = st.ctx.P (.inl (.y2 d)) ∧
  denseVal st dgc d4.y3Id = st.ctx.P (.inl (.y3 d)) ∧
  denseVal st dgc d4.y5Id = st.ctx.P (.inl (.y5 d)) ∧
  denseVal st dgc d4.y6Id = st.ctx.P (.inl (.y6 d)) ∧
  denseVal st dgc d4.y5PrevId = st.ctx.P (.inl (.y5 prv)) ∧
  denseVal st dgc d4.y6PrevId = st.ctx.P (.inl (.y6 prv)) ∧
  denseVal st dgc d4.y5NextId = st.ctx.P (.inl (.y5 nxt)) ∧
  denseVal st dgc d4.y6NextId = st.ctx.P (.inl (.y6 nxt)) ∧
  denseVal st dgc d4.azId = st.ctx.P (.inl (.azim d)) ∧
  denseVal st dgc d4.tauId = st.ctx.P (.inl (.tau (st.ctx.gdata.faceOf d))) ∧
  d4.e5Cls = Core.edgeClass fs prv ∧ d4.e6Cls = Core.edgeClass fs d ∧
  d4.diagGe3 = Core.inPairs fs.ge3Pairs (d.2, prv.1) ∧
  d4.diagGeS8 = Core.inPairs fs.geS8Pairs (d.2, prv.1) ∧
  d4.isQuad4 = Core.isQuad4Face fs (st.ctx.gdata.faces.getD d4.fi []) ∧
  d4.isPent1 = Core.isPent1Face fs d prv nxt (st.ctx.gdata.faces.getD d4.fi [])

/-- Correctness of the dense cache's entries for darts in pentagonal faces. -/
abbrev CachePentagonDartValid (st : LpGeoState) (fs : DenseFaceState)
    (dgc : DenseGraphCache) : Prop :=
  ∀ (i : Nat) (_hi : i < dgc.nD5),
  let d5 := dgc.dk5Tree.getD 3 i defaultD5Info
  let d := dk st.ctx.gdata 5 i
  d5.fi = st.ctx.gdata.faceOf d ∧ d5.fi < dgc.nF ∧
  d5.isOld = fs.oldFlags.getD d5.fi false ∧
  d5.tauId < dgc.nVars ∧
  denseVal st dgc d5.tauId = st.ctx.P (.inl (.tau (st.ctx.gdata.faceOf d))) ∧
  d5.isPent0 = Core.isPent0Face fs (st.ctx.gdata.faces.getD d5.fi [])

/-- Correctness of the dense cache's entries for darts in hexagonal faces. -/
abbrev CacheHexagonDartValid (st : LpGeoState) (fs : DenseFaceState)
    (dgc : DenseGraphCache) : Prop :=
  ∀ (i : Nat) (_hi : i < dgc.nD6),
  let d6 := dgc.dk6Tree.getD 3 i defaultD6Info
  let d := dk st.ctx.gdata 6 i
  d6.fi = st.ctx.gdata.faceOf d ∧ d6.fi < dgc.nF ∧
  d6.isOld = fs.oldFlags.getD d6.fi false ∧
  d6.tauId < dgc.nVars ∧
  denseVal st dgc d6.tauId = st.ctx.P (.inl (.tau (st.ctx.gdata.faceOf d)))

/-- Relate the dense graph tables and variable indices to the geometric state. -/
structure DenseCacheValid (st : LpGeoState) (fs : DenseFaceState) (dgc : DenseGraphCache) : Prop
  where
  faces_eq     : st.ctx.L = fs.faces
  nE_eq        : dgc.nE = st.ctx.gdata.elements.length
  nF_eq        : dgc.nF = st.ctx.gdata.faces.length
  nD_eq        : dgc.nD = st.ctx.gdata.darts.length
  nD3_eq       : dgc.nD3 = (st.ctx.gdata.dartsK 3).length
  nD4_eq       : dgc.nD4 = (st.ctx.gdata.dartsK 4).length
  nD5_eq       : dgc.nD5 = (st.ctx.gdata.dartsK 5).length
  nD6_eq       : dgc.nD6 = (st.ctx.gdata.dartsK 6).length
  nE_lt        : dgc.nE ≤ 31
  nEd_lt       : dgc.nEd ≤ 63
  nF_lt        : dgc.nF < 32
  nD_lt        : dgc.nD ≤ 127
  nVars_le     : dgc.nVars ≤ 512
  baseLn_eq    : dgc.baseLn = dgc.nE
  baseRho_eq   : dgc.baseRho = dgc.baseLn + dgc.nE
  baseYe_eq    : dgc.baseYe = dgc.baseRho + dgc.nE
  baseSol_eq   : dgc.baseSol = dgc.baseYe + dgc.nEd
  baseTau_eq   : dgc.baseTau = dgc.baseSol + dgc.nF
  baseAz_eq    : dgc.baseAz = dgc.baseTau + dgc.nF
  baseRh_eq    : dgc.baseRh = dgc.baseAz + dgc.nD
  nVars_eq     : dgc.nVars = dgc.baseRh + dgc.nD
  elems_eq     : dgc.elems = st.ctx.gdata.elements
  elems_lt     : ∀ v ∈ dgc.elems, v < 32
  elemMask_iff : ∀ v : Nat, bitTest dgc.elemMask v = true ↔ v ∈ st.ctx.gdata.elements
  edges_len    : dgc.edges.length = dgc.nEd
  edgeClasses_eq : dgc.edgeClasses = dgc.edges.map (fun e => Core.edgeClass fs e)
  edges_mem    : ∀ ei < dgc.nEd, ∃ d ∈ st.ctx.gdata.darts,
    let e := dgc.edges.getD ei (0, 0)
    (e.1 = d.1 ∧ e.2 = d.2) ∨ (e.1 = d.2 ∧ e.2 = d.1)
  edgeIdx_spec : ∀ {u v : Nat} {ei : Nat}, u < 32 → v < 32 →
    findEdgeIdx dgc u v = some ei →
    ei < dgc.nEd ∧
    let e := dgc.edges.getD ei (0, 0)
    ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u))
  rawPair_spec : ∀ {u v : Nat}, u < 32 → v < 32 →
    let w := getRawPairWord dgc.rawPairNat u v
    Nat.land w 1 = 1 →
    (u, v) ∈ st.ctx.gdata.darts ∧
    Nat.land (Nat.shiftRight w 8) 31 = st.ctx.gdata.faceOf (u, v) ∧
    Nat.land (Nat.shiftRight w 8) 31 < dgc.nF ∧
    Nat.land (Nat.shiftRight w 13) 127 = (st.ctx.gdata.faces.getD (st.ctx.gdata.faceOf (u, v))
      []).length ∧
    Nat.land (Nat.shiftRight w 20) 31 = (st.ctx.gdata.nextDart (u, v)).2 ∧
    Nat.land (Nat.shiftRight w 25) 31 = (st.ctx.gdata.prevDart (u, v)).1 ∧
    (st.ctx.gdata.nextDart (u, v)).1 = v ∧
    (st.ctx.gdata.prevDart (u, v)).2 = u
  nodeInfo_spec : CacheNodeInfoValid st dgc
  faceInfo_spec : CacheFaceInfoValid st fs dgc
  dartInfo_spec : CacheDartInfoValid st fs dgc
  dk3_spec : CacheTriangleDartValid st fs dgc
  dk4_spec : CacheQuadrilateralDartValid st fs dgc
  dk5_spec : CachePentagonDartValid st fs dgc
  dk6_spec : CacheHexagonDartValid st fs dgc

/-! ## §4 Helpers for `buildDenseCache_sound` (v2 Bit-Packed Cache) -/

private theorem elementsGo_eq (l : List Nat) :
    Core.elementsGo l = GraphData.elements.go l := by
  induction l with
  | nil => rfl
  | cons x t ih => unfold Core.elementsGo GraphData.elements.go; rw [ih]; by_cases h : x ∈ t <;>
    simp [h]

private theorem elementsOfFaces_eq (faces : List (List Nat)) :
    Core.elementsOfFaces faces = ({ faces := faces } : GraphData).elements := by
  unfold Core.elementsOfFaces GraphData.elements; exact elementsGo_eq _

private theorem getElem_eq_of_eq {α : Type*} (l : List α) {i j : Nat} (hi : i < l.length) (hj : j <
  l.length) (h : i = j) :
    l[i]'hi = l[j]'hj := by subst h; rfl

private theorem listPairs_getElem (f : List Nat) (k : Nat) (hk : k < (Core.listPairs f).length) :
    (Core.listPairs f)[k] = (f[k]'(by rwa [listPairs_length_eq] at hk),
      f[(k + 1) % f.length]'(Nat.mod_lt _ (by have := listPairs_length_eq f; omega))) := by
  cases f with
  | nil => simp [Core.listPairs] at hk
  | cons a t =>
    have hk' : k < (a :: t).length := by rwa [listPairs_length_eq] at hk
    simp only [Core.listPairs, rot1, List.getElem_zip]
    refine Prod.ext rfl ?_
    by_cases hlast : k + 1 < (a :: t).length
    · rw [List.getElem_append_left (by simp only [List.length_cons] at hlast; omega)]
      have h1 : (a :: t)[(k + 1) % (a :: t).length]'(Nat.mod_lt _ (by simp)) = (a :: t)[k + 1]'hlast
        :=
        getElem_eq_of_eq _ _ _ (Nat.mod_eq_of_lt hlast)
      rw [h1]; simp
    · have heq : k + 1 = (a :: t).length := by omega
      rw [List.getElem_append_right (by simp only [List.length_cons] at heq; omega)]
      have h1 : (a :: t)[(k + 1) % (a :: t).length]'(Nat.mod_lt _ (by simp)) = (a :: t)[0]'(by simp)
        :=
        getElem_eq_of_eq _ _ _ (by rw [heq, Nat.mod_self])
      rw [h1]; simp [show k - t.length = 0 by simp only [List.length_cons] at heq; omega]

private theorem listPairs_next_prev_endpoints (f : List Nat) (k : Nat) (hk : k < (Core.listPairs
  f).length) :
    let prs := Core.listPairs f
    (prs.getD ((k + 1) % prs.length) prs[k]).1 = prs[k].2 ∧
    (prs.getD ((k + prs.length - 1) % prs.length) prs[k]).2 = prs[k].1 := by
  have hlen : (Core.listPairs f).length = f.length := listPairs_length_eq f
  have hpos : 0 < (Core.listPairs f).length := by omega
  have h1 : (k + 1) % (Core.listPairs f).length < (Core.listPairs f).length := Nat.mod_lt _ hpos
  have h2 : (k + (Core.listPairs f).length - 1) % (Core.listPairs f).length < (Core.listPairs
    f).length := Nat.mod_lt _ hpos
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some,
      listPairs_getElem f k hk, listPairs_getElem f _ h1, listPairs_getElem f _ h2]
  refine ⟨getElem_eq_of_eq f _ _ (by rw [hlen]), getElem_eq_of_eq f _ _ ?_⟩
  rw [hlen, Nat.mod_add_mod]
  have : k + f.length - 1 + 1 = k + f.length := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem flatten_map_listPairs_getElem (fs : List (List Nat)) :
    ∀ (i : Nat) (hi : i < fs.length) (j : Nat) (hj : j < (Core.listPairs fs[i]).length),
      let off := ((fs.take i).map List.length).sum
      ∃ (hlt : off + j < (fs.map Core.listPairs).flatten.length),
        (fs.map Core.listPairs).flatten[off + j]'hlt = (Core.listPairs fs[i])[j]'hj := by
  induction fs with
  | nil => intro _ hi; cases hi
  | cons f rest ih =>
    intro i hi j hj
    cases i with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
                 List.map_cons, List.flatten_cons, List.getElem_cons_zero] at hj ⊢
      refine ⟨by simp; omega, List.getElem_append_left hj⟩
    | succ i' =>
      have hi' : i' < rest.length := by simp at hi; omega
      have hj' : j < (Core.listPairs rest[i']).length := by simpa using hj
      obtain ⟨hlt, heq⟩ := ih i' hi' j hj'
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons,
                 List.getElem_cons_succ]
      have hlen : (Core.listPairs f).length = f.length := listPairs_length_eq f
      refine ⟨by simp only [List.length_append, hlen]; omega, ?_⟩
      rw [List.getElem_append_right (by rw [hlen]; omega)]
      exact (getElem_eq_of_eq _ _ hlt (by rw [hlen]; omega)).trans heq

private abbrev RawDartIndexSpec (g : GraphData) (fi0 di0 : Nat)
    (fs : List (List Nat)) : Prop :=
  let rds := buildRawDartsAll fi0 di0 fs
  rds.length = (fs.map Core.listPairs).flatten.length ∧
  ∀ (k : Nat) (hk : k < rds.length),
    let rd := rds[k]
    let d := (fs.map Core.listPairs).flatten[k]'(by
      rw [← buildRawDartsAll_length fi0 di0 fs]
      exact hk)
    rd.d = d ∧ rd.di = di0 + k ∧ rd.fi = g.faceOf d ∧ rd.fi < g.faces.length ∧
    rd.flen = (g.faces.getD rd.fi []).length ∧
    rd.nextD = g.nextDart d ∧ rd.prevD = g.prevDart d ∧
    rd.nextD.1 = d.2 ∧ rd.prevD.2 = d.1 ∧
    di0 ≤ rd.nextDi ∧ rd.nextDi < di0 + rds.length ∧
    (fs.map Core.listPairs).flatten.getD (rd.nextDi - di0) (0, 0) = rd.nextD ∧
    di0 ≤ rd.prevDi ∧ rd.prevDi < di0 + rds.length ∧
    (fs.map Core.listPairs).flatten.getD (rd.prevDi - di0) (0, 0) = rd.prevD

private theorem buildRawDartsAll_spec (g : GraphData) (hnd : g.darts.Nodup) :
    ∀ (fi0 di0 : Nat) (fs : List (List Nat)),
      (∀ j (hj : j < fs.length), ∃ hlt : fi0 + j < g.faces.length, fs[j] = g.faces[fi0 + j]'hlt) →
      (∀ j (hj : j < fs.length), 0 < fs[j].length) →
      RawDartIndexSpec g fi0 di0 fs := by
  intro fi0 di0 fs
  induction fs generalizing fi0 di0 with
  | nil => intro _ _; exact ⟨rfl, fun _ hk => by cases hk⟩
  | cons f rest ih =>
    intro halign hne
    obtain ⟨hfi0_lt, hf_eq⟩ := halign 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hfi0_lt hf_eq
    have hfi0_pl : fi0 < g.pairLists.length := by simpa [GraphData.pairLists] using hfi0_lt
    have hpl_eq : Core.listPairs f = g.pairLists[fi0] := by
      simp [GraphData.pairLists, ← hf_eq, listPairs_eq_gd]
    have hface := buildRawDartsFace_spec fi0 f.length (Core.listPairs f) di0 (listPairs_length_eq
      f).symm
    have halign' : ∀ j (hj : j < rest.length), ∃ hlt : fi0 + 1 + j < g.faces.length, rest[j] =
      g.faces[fi0 + 1 + j]'hlt := by
      intro j hj; obtain ⟨hlt, heq⟩ := halign (j + 1) (by simp; omega)
      exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using heq⟩
    have hne' : ∀ j (hj : j < rest.length), 0 < rest[j].length := fun j hj =>
      hne (j + 1) (by simp; omega)
    obtain ⟨hlen_r, hspec_r⟩ := ih (fi0 + 1) (di0 + (Core.listPairs f).length) halign' hne'
    refine ⟨buildRawDartsAll_length fi0 di0 (f :: rest), fun k hk => ?_⟩
    set rds1 := buildRawDartsFace fi0 f.length (Core.listPairs f) di0
    set rds2 := buildRawDartsAll (fi0 + 1) (di0 + (Core.listPairs f).length) rest
    have hlen1 : rds1.length = (Core.listPairs f).length := hface.1
    have hcons : buildRawDartsAll fi0 di0 (f :: rest) = rds1 ++ rds2 := buildRawDartsAll_cons fi0
      di0 f rest
    by_cases hk1 : k < (Core.listPairs f).length
    · have hrd_eq : (buildRawDartsAll fi0 di0 (f :: rest))[k]'hk = rds1[k]'(by omega) := by
        simp only [hcons]; exact List.getElem_append_left (by omega)
      have hd_eq : ((f :: rest).map Core.listPairs).flatten[k]'(by
          rw [← buildRawDartsAll_length fi0 di0]
          exact hk) =
          (Core.listPairs f)[k]'hk1 := by
        simp only [List.map_cons, List.flatten_cons]; exact List.getElem_append_left hk1
      have hs := hface.2 k hk1
      have hdm : (Core.listPairs f)[k] ∈ g.pairLists[fi0] := by
        rw [← hpl_eq]
        exact List.getElem_mem hk1
      have hfo : g.faceOf (Core.listPairs f)[k] = fi0 := by
        unfold GraphData.faceOf
        have hfind : g.pairLists.findIdx? (fun l => l.contains (Core.listPairs f)[k]) = some fi0 :=
          by
          rw [List.findIdx?_eq_some_iff_getElem]
          refine ⟨hfi0_pl, List.contains_iff_mem.mpr hdm, fun j hj => ?_⟩
          by_contra hc
          have ht : g.pairLists[j].contains (Core.listPairs f)[k] = true := by
            cases hb : g.pairLists[j].contains (Core.listPairs f)[k] <;> simp_all
          have hdisj := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hnd).2 j fi0
            (Nat.lt_trans hj hfi0_pl) hfi0_pl hj
          exact hdisj (List.contains_iff_mem.mp ht) hdm
        rw [hfind]; rfl
      have hpos_eq : g.posInFace (Core.listPairs f)[k] = k := by
        unfold GraphData.posInFace
        rw [hfo, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi0_pl, Option.getD_some]
        have hnd_pl : (g.pairLists[fi0]).Nodup := (List.nodup_flatten.mp hnd).1 _ (List.getElem_mem
          hfi0_pl)
        have hkeq : (Core.listPairs f)[k] = g.pairLists[fi0][k]'(by rw [← hpl_eq]; exact hk1) := by
          simp [hpl_eq]
        rw [hkeq]; exact List.Nodup.idxOf_getElem hnd_pl k (by rw [← hpl_eq]; exact hk1)
      have hgetD_f : g.faces.getD fi0 [] = f := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi0_lt, Option.getD_some, hf_eq]
      have hgetD_pl : g.pairLists.getD fi0 [] = Core.listPairs f := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi0_pl, Option.getD_some, hpl_eq]
      have hend := listPairs_next_prev_endpoints f k hk1
      have hpos_lp : 0 < (Core.listPairs f).length := by omega
      have hlt_nxt : (k + 1) % (Core.listPairs f).length < (Core.listPairs f).length := Nat.mod_lt _
        hpos_lp
      have hlt_prv : (k + (Core.listPairs f).length - 1) % (Core.listPairs f).length <
        (Core.listPairs f).length := Nat.mod_lt _ hpos_lp
      have htot_len : (buildRawDartsAll fi0 di0 (f :: rest)).length = rds1.length + rds2.length :=
        by
        rw [hcons, List.length_append]
      dsimp only [rds1] at hs ⊢
      rw [hrd_eq, hd_eq]
      refine ⟨hs.1, hs.2.1, by rw [hs.2.2.1, hfo], by rw [hs.2.2.1]; exact hfi0_lt,
        by rw [hs.2.2.1, hs.2.2.2.1, hgetD_f],
        by rw [hs.2.2.2.2.1]; unfold GraphData.nextDart; dsimp only; rw [hfo, hgetD_pl, hpos_eq],
        by rw [hs.2.2.2.2.2.1]; unfold GraphData.prevDart; dsimp only; rw [hfo, hgetD_pl, hpos_eq],
        by rw [hs.2.2.2.2.1]; exact hend.1,
        by rw [hs.2.2.2.2.2.1]; exact hend.2,
        by rw [hs.2.2.2.2.2.2.1]; omega,
        by rw [hs.2.2.2.2.2.2.1, htot_len, hlen1]; omega,
        ?_,
        by rw [hs.2.2.2.2.2.2.2]; omega,
        by rw [hs.2.2.2.2.2.2.2, htot_len, hlen1]; omega,
        ?_⟩
      · rw [hs.2.2.2.2.2.2.1]; simp only [List.map_cons, List.flatten_cons, Nat.add_sub_cancel_left]
        rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by
              rw [List.length_append]
              exact Nat.lt_of_lt_of_le hlt_nxt (Nat.le_add_right _ _)),
            Option.getD_some,
            List.getElem_append_left hlt_nxt, hs.2.2.2.2.1, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hlt_nxt, Option.getD_some]
      · rw [hs.2.2.2.2.2.2.2]; simp only [List.map_cons, List.flatten_cons, Nat.add_sub_cancel_left]
        rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by
              rw [List.length_append]
              exact Nat.lt_of_lt_of_le hlt_prv (Nat.le_add_right _ _)),
            Option.getD_some,
            List.getElem_append_left hlt_prv, hs.2.2.2.2.2.1, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hlt_prv, Option.getD_some]
    · have htot_len : (buildRawDartsAll fi0 di0 (f :: rest)).length = rds1.length + rds2.length :=
      by
        rw [hcons, List.length_append]
      have hk2 : k - (Core.listPairs f).length < rds2.length := by omega
      have hrd_eq : (buildRawDartsAll fi0 di0 (f :: rest))[k]'hk = rds2[k - (Core.listPairs
        f).length]'hk2 := by
        simp only [hcons]
        rw [List.getElem_append_right (by omega)]
        simp [hlen1]
      have hd_eq : ((f :: rest).map Core.listPairs).flatten[k]'(by
          rw [← buildRawDartsAll_length fi0 di0]
          exact hk) =
          (rest.map Core.listPairs).flatten[k - (Core.listPairs f).length]'(by rw [←
            buildRawDartsAll_length (fi0 + 1) (di0 + (Core.listPairs f).length)]; exact hk2) := by
        simp only [List.map_cons, List.flatten_cons]
        exact List.getElem_append_right (by omega)
      obtain ⟨hs_d, hs_di, hs_fi, hs_filt, hs_fl, hs_nxt, hs_prv, hs_n1, hs_p2,
              hs_ndi_lo, hs_ndi_hi, hs_ndi_eq, hs_pdi_lo, hs_pdi_hi, hs_pdi_eq⟩ :=
        hspec_r (k - (Core.listPairs f).length) hk2
      change di0 + (Core.listPairs f).length ≤ rds2[k - (Core.listPairs f).length].nextDi
        at hs_ndi_lo
      change rds2[k - (Core.listPairs f).length].nextDi < di0 + (Core.listPairs f).length +
        rds2.length at hs_ndi_hi
      change di0 + (Core.listPairs f).length ≤ rds2[k - (Core.listPairs f).length].prevDi
        at hs_pdi_lo
      change rds2[k - (Core.listPairs f).length].prevDi < di0 + (Core.listPairs f).length +
        rds2.length at hs_pdi_hi
      rw [hrd_eq, hd_eq]
      refine ⟨hs_d, by rw [hs_di]; omega, hs_fi, hs_filt, hs_fl, hs_nxt, hs_prv, hs_n1, hs_p2,
        by omega, by rw [htot_len, hlen1]; omega, ?_, by omega, by rw [htot_len, hlen1]; omega, ?_⟩
      · have hlt_r : rds2[k - (Core.listPairs f).length].nextDi - (di0 + (Core.listPairs f).length)
        <
            (rest.map Core.listPairs).flatten.length := by rw [← hlen_r]; omega
        simp only [List.map_cons, List.flatten_cons]
        rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp only [List.length_append]; omega), Option.getD_some,
            List.getElem_append_right (by omega)]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_r,
          Option.getD_some] at hs_ndi_eq
        exact (getElem_eq_of_eq _ _ hlt_r (by omega)).trans hs_ndi_eq
      · have hlt_r : rds2[k - (Core.listPairs f).length].prevDi - (di0 + (Core.listPairs f).length)
        <
            (rest.map Core.listPairs).flatten.length := by rw [← hlen_r]; omega
        simp only [List.map_cons, List.flatten_cons]
        rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp only [List.length_append]; omega), Option.getD_some,
            List.getElem_append_right (by omega)]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_r,
          Option.getD_some] at hs_pdi_eq
        exact (getElem_eq_of_eq _ _ hlt_r (by omega)).trans hs_pdi_eq

private theorem rawDartsAll_darts (fi di : Nat) (faces : List (List Nat)) :
    (buildRawDartsAll fi di faces).map (fun rd => rd.d) =
      (faces.map Core.listPairs).flatten := by
  induction faces generalizing fi di with
  | nil => rfl
  | cons f rest ih =>
    rw [buildRawDartsAll_cons]
    simp only [List.map_append, List.map_cons, List.flatten_cons, ih]
    congr 1
    have hs := buildRawDartsFace_spec fi f.length (Core.listPairs f) di (listPairs_length_eq
      f).symm
    apply List.ext_getElem (by rw [List.length_map]; exact hs.1)
    intro j hj1 hj2; simp only [List.getElem_map]; exact (hs.2 j hj2).1

private theorem graphDartVertexBounds {g : GraphData} {fs : DenseFaceState}
    (hgdata : g = { faces := fs.faces })
    (hverts : ∀ f ∈ fs.faces, 0 < f.length ∧ ∀ x ∈ f, x < 32) :
    ∀ d ∈ g.darts, d.1 < 32 ∧ d.2 < 32 := by
  intro d hd
  obtain ⟨ps, hps, hdm⟩ := List.mem_flatten.mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hps
  have hff : f ∈ fs.faces := by rw [hgdata] at hf; exact hf
  have hfl := (hverts f hff).2
  unfold GraphData.listPairs at hdm
  have hp := List.of_mem_zip hdm
  refine ⟨hfl d.1 hp.1, hfl d.2 ?_⟩
  cases f with
  | nil => simp [GraphData.rot1] at hp
  | cons a t =>
    simp only [GraphData.rot1, List.mem_append, List.mem_singleton] at hp
    rcases hp.2 with ht | rfl
    · exact List.mem_cons_of_mem _ ht
    · exact List.mem_cons_self ..

private theorem elementsGo_spec (l : List Nat) :
    (Core.elementsGo l).Nodup ∧ ∀ x, x ∈ Core.elementsGo l ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨List.nodup_nil, fun _ => Iff.rfl⟩
  | cons a tl ih =>
    unfold Core.elementsGo
    by_cases hc : tl.contains a = true
    · rw [ite_eq_left hc]; refine ⟨ih.1, fun x => ?_⟩
      rw [ih.2, List.mem_cons]; constructor
      · exact Or.inr
      · rintro (rfl | h)
        · exact List.contains_iff_mem.mp hc
        · exact h
    · rw [ite_eq_right hc]
      have hna : a ∉ tl := fun h => hc (List.contains_iff_mem.mpr h)
      refine ⟨List.nodup_cons.mpr ⟨fun h => hna ((ih.2 a).mp h), ih.1⟩, fun x => ?_⟩
      rw [List.mem_cons, List.mem_cons, ih.2]

private theorem rawDartPackingBounds {fs : DenseFaceState} {st : LpGeoState} :
    let g := st.ctx.gdata
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    let elems := elementsOfFacesFast fs.faces
    let edRes := dedupEdgesAndIdx rawDarts 0 0 0
    let nEd := edRes.2.1
    let nE := elems.length
    let nF := fs.faces.length
    let nD := rawDarts.length
    let baseLn := nE
    let baseRho := Nat.add baseLn nE
    let baseYe := Nat.add baseRho nE
    let baseSol := Nat.add baseYe nEd
    let baseTau := Nat.add baseSol nF
    let baseAz := Nat.add baseTau nF
    let baseRh := Nat.add baseAz nD
    let nVars := Nat.add baseRh nD
    let allDarts := rawDarts.map (fun rd => rd.d)
    (g = { faces := fs.faces }) →
    (nF < 32 ∧ ∀ f ∈ fs.faces, 0 < f.length ∧ ∀ x ∈ f, x < 32) →
    (nE ≤ 31 ∧ nEd ≤ 63 ∧ nD ≤ 127 ∧ nVars ≤ 512) →
    (allDarts = g.darts) →
    (∀ d ∈ allDarts, d.1 < 32 ∧ d.2 < 32) →
    (RawDartIndexSpec g 0 0 fs.faces) →
    ∀ rd ∈ rawDarts,
      rd.d.1 < 32 ∧
        rd.d.2 < 32 ∧
          rd.di < 128 ∧
            rd.fi < 32 ∧ rd.flen < 128 ∧ rd.nextD.2 < 32 ∧ rd.prevD.1 < 32 := by
  intro g rawDarts elems edRes nEd nE nF nD baseLn baseRho baseYe baseSol baseTau baseAz baseRh
    nVars allDarts hgdata hfb_parts hsz_ok hallDarts_eq hd_lt32 hraw_spec rd hrd
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hrd
  have hr := hraw_spec.2 m hm; dsimp only at hr
  have hdm : rawDarts[m].d ∈ allDarts := List.mem_map.mpr ⟨rawDarts[m], List.getElem_mem hm, rfl⟩
  have hd32 := hd_lt32 _ hdm
  have hraw_len : rawDarts.length = (fs.faces.map Core.listPairs).flatten.length :=
    buildRawDartsAll_length 0 0 fs.faces
  have hnxt_m : rawDarts[m].nextD ∈ allDarts := by
    have hm2 : rawDarts[m].nextDi < (fs.faces.map Core.listPairs).flatten.length := by
      have h1 : rawDarts[m].nextDi < 0 + rawDarts.length := hr.2.2.2.2.2.2.2.2.2.2.1
      omega
    have hfl := hr.2.2.2.2.2.2.2.2.2.2.2.1
    rw [Nat.sub_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm2, Option.getD_some]
      at hfl
    rw [hallDarts_eq]
    have hg_d : g.darts = (fs.faces.map Core.listPairs).flatten := by
      change (g.faces.map GraphData.listPairs).flatten = _; rw [hgdata]; rfl
    rw [hg_d, ← hfl]; exact List.getElem_mem hm2
  have hprv_m : rawDarts[m].prevD ∈ allDarts := by
    have hm2 : rawDarts[m].prevDi < (fs.faces.map Core.listPairs).flatten.length := by
      have h1 : rawDarts[m].prevDi < 0 + rawDarts.length := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      omega
    have hfl := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [Nat.sub_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm2, Option.getD_some]
      at hfl
    rw [hallDarts_eq]
    have hg_d : g.darts = (fs.faces.map Core.listPairs).flatten := by
      change (g.faces.map GraphData.listPairs).flatten = _; rw [hgdata]; rfl
    rw [hg_d, ← hfl]; exact List.getElem_mem hm2
  have hfl_le : rawDarts[m].flen ≤ nD := by
    rw [hr.2.2.2.2.1]
    have hfi_f : rawDarts[m].fi < fs.faces.length := by rw [hgdata] at hr; exact hr.2.2.2.1
    have hmem_f : g.faces.getD rawDarts[m].fi [] ∈ fs.faces := by
      rw [hgdata, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi_f, Option.getD_some]
      exact List.getElem_mem hfi_f
    have hsub : (Core.listPairs (g.faces.getD rawDarts[m].fi [])).length ≤ (fs.faces.map
      Core.listPairs).flatten.length := by
      have hmem_m : Core.listPairs (g.faces.getD rawDarts[m].fi []) ∈ fs.faces.map Core.listPairs
        :=
        List.mem_map_of_mem hmem_f
      have hmem_l : (Core.listPairs (g.faces.getD rawDarts[m].fi [])).length ∈ (fs.faces.map
        Core.listPairs).map List.length :=
        List.mem_map_of_mem hmem_m
      rw [List.length_flatten]
      exact List.le_sum_of_mem hmem_l
    rw [listPairs_length_eq] at hsub
    have hnD_len : nD = rawDarts.length := rfl
    rw [hnD_len, hraw_len]; exact hsub
  have hfi_lt32 : rawDarts[m].fi < 32 := by
    have h1 : rawDarts[m].fi < fs.faces.length := by rw [hgdata] at hr; exact hr.2.2.2.1
    have h2 : fs.faces.length < 32 := hfb_parts.1
    omega
  refine ⟨hd32.1, hd32.2, ?_, hfi_lt32, ?_, (hd_lt32 _ hnxt_m).2, (hd_lt32 _ hprv_m).1⟩
  · rw [hr.2.1]
    have hsize := hsz_ok.2.2.1
    have hnD_len : nD = rawDarts.length := rfl
    omega
  · have hsize := hsz_ok.2.2.1
    omega

private theorem rawPairLookup {fs : DenseFaceState} {st : LpGeoState} :
    let g := st.ctx.gdata
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    let nF := fs.faces.length
    let allDarts := rawDarts.map (fun rd => rd.d)
    (g = { faces := fs.faces }) →
    (allDarts = g.darts) →
    (∀ d ∈ allDarts, d.1 < 32 ∧ d.2 < 32) →
    (g.darts.Nodup) →
    (RawDartIndexSpec g 0 0 fs.faces) →
    (
      ∀ rd ∈ rawDarts,
        rd.d.1 < 32 ∧
          rd.d.2 < 32 ∧
            rd.di < 128 ∧
              rd.fi < 32 ∧ rd.flen < 128 ∧ rd.nextD.2 < 32 ∧ rd.prevD.1 < 32) →
    (
      ∀ (u v : ℕ),
        u < 32 →
          v < 32 →
            getRawPairWord (buildRawPairNat rawDarts 0) u v =
              match List.find? (fun rd => decide (rd.d = (u, v))) rawDarts with
              | some rd => packRawDart rd
              | none => getWord32 0 (pairKey u v)) →
    ∀ {d : ℕ × ℕ},
      d ∈ g.darts →
        ∃ k,
          ∃ (hk : k < rawDarts.length),
            let rd := rawDarts[k];
            let w := getRawPairWord (buildRawPairNat rawDarts 0) d.1 d.2;
            w = packRawDart rd ∧
              w.land 1 = 1 ∧
                (w.shiftRight 1).land 127 = rd.di ∧
                  (w.shiftRight 8).land 31 = rd.fi ∧
                    (w.shiftRight 13).land 127 = rd.flen ∧
                      (w.shiftRight 20).land 31 = rd.nextD.2 ∧
                        (w.shiftRight 25).land 31 = rd.prevD.1 ∧
                          rd.d = d ∧
                            rd.di = k ∧
                              rd.fi = g.faceOf d ∧
                                rd.fi < nF ∧
                                  rd.flen = (g.faces.getD rd.fi []).length ∧
                                    rd.nextD = g.nextDart d ∧
                                      rd.prevD = g.prevDart d ∧
                                        rd.nextD.1 = d.2 ∧ rd.prevD.2 = d.1 := by
  intro g rawDarts nF allDarts hgdata hallDarts_eq hd_lt32 hnd_darts hraw_spec hrd_pack_bounds
    hrawPair d hd
  have hda : d ∈ allDarts := hallDarts_eq ▸ hd
  have hdlt := hd_lt32 d hda
  obtain ⟨k, hk, hdk⟩ := List.getElem_of_mem hda
  have hk_raw : k < rawDarts.length := by simpa [allDarts] using hk
  have hrk := hraw_spec.2 k hk_raw
  have hdk_eq : rawDarts[k].d = d := by simpa [allDarts] using hdk
  have hfind : rawDarts.find? (fun rd => decide (rd.d = d)) = some rawDarts[k] := by
    have hm : rawDarts[k] ∈ rawDarts := List.getElem_mem hk_raw
    cases hf : rawDarts.find? (fun rd => decide (rd.d = d)) with
    | none =>
      have := (List.find?_eq_none.mp hf) rawDarts[k] hm
      exact absurd (decide_eq_true hdk_eq) this
    | some rd' =>
      have hsat := List.find?_some hf
      have hmem' := List.mem_of_find?_eq_some hf
      obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hmem'
      have heq_d : rawDarts[k'].d = rawDarts[k].d := (of_decide_eq_true hsat).trans hdk_eq.symm
      have hkk : k' = k := by
        have hnd_a : allDarts.Nodup := hallDarts_eq ▸ hnd_darts
        have hfin := List.nodup_iff_injective_getElem.mp hnd_a
          (a₁ := ⟨k', by simpa [allDarts] using hk'⟩) (a₂ := ⟨k, hk⟩) (by simpa [allDarts] using
            heq_d)
        exact Fin.mk.inj hfin
      subst hkk; rfl
  have hget := hrawPair d.1 d.2 hdlt.1 hdlt.2
  rw [hfind] at hget
  have hb := hrd_pack_bounds rawDarts[k] (List.getElem_mem hk_raw)
  have hunp := packRawDart_unpack rawDarts[k] hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1
    hb.2.2.2.2.2.2
  have hd_flat : (fs.faces.map Core.listPairs).flatten[k]'(by
      rw [← buildRawDartsAll_length 0 0]
      exact hk_raw) = d :=
    hrk.1.symm.trans hdk_eq
  rw [hd_flat] at hrk
  exact ⟨k, hk_raw, hget, hget ▸ hunp.1, hget ▸ hunp.2.1, hget ▸ hunp.2.2.1, hget ▸ hunp.2.2.2.1,
    hget ▸ hunp.2.2.2.2.1, hget ▸ hunp.2.2.2.2.2,
    hdk_eq, by simpa using hrk.2.1, hrk.2.2.1, by rw [hgdata] at hrk; exact hrk.2.2.2.1,
    hrk.2.2.2.2.1, hrk.2.2.2.2.2.1, hrk.2.2.2.2.2.2.1, hrk.2.2.2.2.2.2.2.1, hrk.2.2.2.2.2.2.2.2.1⟩

private theorem cacheEdgeClass {fs : DenseFaceState} :
    let supMask := buildPairListMask fs.supEdges 0
    let flatMask := buildPairListMask fs.flatEdges 0
    (
      ∀ {u v : ℕ},
        u < 32 →
          v < 32 → bitTest supMask (pairKey u v) = inPairs fs.supEdges (u, v)) →
    (
      ∀ {u v : ℕ},
        u < 32 →
          v < 32 → bitTest flatMask (pairKey u v) = inPairs fs.flatEdges (u, v)) →
    ∀ (d : ℕ × ℕ),
      d.1 < 32 →
        d.2 < 32 →
          (if (!(!supMask.beq 0 || !flatMask.beq 0)) = true then 0
            else
              if bitTest supMask (pairKey d.1 d.2) = true then 2
              else if bitTest flatMask (pairKey d.1 d.2) = true then 1 else 0) =
            edgeClass fs d := by
  intro supMask flatMask hsupMask_eq hflatMask_eq d hd1 hd2
  unfold Core.edgeClass
  by_cases hhas : (!Nat.beq supMask 0 || !Nat.beq flatMask 0) = true
  · simp only [hhas, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hsupMask_eq hd1 hd2, hflatMask_eq hd1 hd2]
  · have h0 : supMask = 0 ∧ flatMask = 0 := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hhas
      constructor
      · exact Nat.eq_of_beq_eq_true (Bool.eq_true_of_not_eq_false hhas.1)
      · exact Nat.eq_of_beq_eq_true (Bool.eq_true_of_not_eq_false hhas.2)
    rw [h0.1] at hsupMask_eq; rw [h0.2] at hflatMask_eq
    have hs0 : inPairs fs.supEdges (d.1, d.2) = false := by
      rw [← hsupMask_eq hd1 hd2]
      exact bitTest_zero _
    have hf0 : inPairs fs.flatEdges (d.1, d.2) = false := by
      rw [← hflatMask_eq hd1 hd2]
      exact bitTest_zero _
    simp only [Bool.eq_false_iff.mpr hhas, Bool.not_false, ↓reduceIte]
    rw [show d = (d.1, d.2) from rfl, hs0, hf0]; rfl

private theorem guardedPairMask_eq (mask : Nat) (pairs : List (Nat × Nat))
    (hmask : ∀ {u v}, u < 32 → v < 32 → bitTest mask (pairKey u v) = inPairs pairs (u, v)) :
    ∀ {u v}, u < 32 → v < 32 →
      (if !Nat.beq mask 0 then bitTest mask (pairKey u v) else false) = inPairs pairs (u, v) := by
  intro u v hu hv
  by_cases hhas : (!Nat.beq mask 0) = true
  · rw [ite_eq_left hhas, hmask hu hv]
  · have h0 : mask = 0 := by
      cases h : Nat.beq mask 0
      · exact absurd (by simp [h]) hhas
      · exact Nat.eq_of_beq_eq_true h
    rw [ite_eq_right hhas, ← hmask hu hv, h0, bitTest_zero]
private theorem nodeIndexValue {fs : DenseFaceState} {st : LpGeoState} :
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    let elems := elementsOfFacesFast fs.faces
    let edRes := dedupEdgesAndIdx rawDarts 0 0 0
    let nEd := edRes.2.1
    let nE := elems.length
    let nF := fs.faces.length
    let nD := rawDarts.length
    let baseLn := nE
    let baseRho := Nat.add baseLn nE
    let baseYe := Nat.add baseRho nE
    let baseSol := Nat.add baseYe nEd
    let baseTau := Nat.add baseSol nF
    let baseAz := Nat.add baseTau nF
    let baseRh := Nat.add baseAz nD
    let nVars := Nat.add baseRh nD
    let dgc0 := assembleDenseCache fs rawDarts elems edRes
    let nmRes := buildNodeIdxAndMask 0 elems 0 0
    (nF < 32 ∧ ∀ f ∈ fs.faces, 0 < f.length ∧ ∀ x ∈ f, x < 32) →
    (nE ≤ 31 ∧ nEd ≤ 63 ∧ nD ≤ 127 ∧ nVars ≤ 512) →
    (∀ v ∈ elems, v < 32) →
    (
      have res := buildNodeIdxAndMask 0 elems 0 0;
      (∀ (k : ℕ), bitTest res.2 k = true ↔ bitTest 0 k = true ∨ k ∈ elems) ∧
        ∀ v < 32,
          getByte res.1 v =
            if v ∈ elems then 0 + List.idxOf v elems else getByte 0 v) →
    ∀ {v : ℕ},
      v ∈ elems →
        let ni := (nmRes.1.shiftRight (v.shiftLeft 3)).land 255;
        ni < nVars ∧ denseVal st dgc0 ni = st.ctx.P (LpVarX.inl (LpVar.yn v)) := by
  intro rawDarts elems edRes nEd nE nF nD baseLn baseRho baseYe baseSol baseTau baseAz baseRh
    nVars dgc0 nmRes hfb_parts hsz_ok helems_lt hnm
  have hbLn : baseLn = nE := rfl
  have hbRho : baseRho = baseLn + nE := rfl
  have hbYe : baseYe = baseRho + nE := rfl
  have hbSol : baseSol = baseYe + nEd := rfl
  have hbTau : baseTau = baseSol + nF := rfl
  have hbAz : baseAz = baseTau + nF := rfl
  have hbRh : baseRh = baseAz + nD := rfl
  have hnVars : nVars = baseRh + nD := rfl
  intro v hv
  have hv32 := helems_lt v hv
  have hni_eq : Nat.land (Nat.shiftRight nmRes.1 (Nat.shiftLeft v 3)) 255 = elems.idxOf v := by
    change getByte nmRes.1 v = elems.idxOf v
    rw [hnm.2 v hv32, ite_eq_left hv, Nat.zero_add]
  have hni_lt : elems.idxOf v < nE := List.idxOf_lt_length_iff.mpr hv
  dsimp only; rw [hni_eq]
  refine ⟨by omega, ?_⟩
  unfold denseVal; dsimp only [dgc0, assembleDenseCache]; rw [ite_eq_left hni_lt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hni_lt, Option.getD_some,
    List.getElem_idxOf]

private theorem edgeIndexValue {fs : DenseFaceState} {st : LpGeoState} :
    let g := st.ctx.gdata
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    let elems := elementsOfFacesFast fs.faces
    let edRes := dedupEdgesAndIdx rawDarts 0 0 0
    let edges := edRes.1
    let nEd := edRes.2.1
    let edgeIdxNat := edRes.2.2
    let nE := elems.length
    let nF := fs.faces.length
    let nD := rawDarts.length
    let baseLn := nE
    let baseRho := Nat.add baseLn nE
    let baseYe := Nat.add baseRho nE
    let baseSol := Nat.add baseYe nEd
    let baseTau := Nat.add baseSol nF
    let baseAz := Nat.add baseTau nF
    let baseRh := Nat.add baseAz nD
    let nVars := Nat.add baseRh nD
    let dgc0 := assembleDenseCache fs rawDarts elems edRes
    let allDarts := rawDarts.map (fun rd => rd.d)
    (nF < 32 ∧ ∀ f ∈ fs.faces, 0 < f.length ∧ ∀ x ∈ f, x < 32) →
    (nE ≤ 31 ∧ nEd ≤ 63 ∧ nD ≤ 127 ∧ nVars ≤ 512) →
    (allDarts = g.darts) →
    (∀ d ∈ allDarts, d.1 < 32 ∧ d.2 < 32) →
    (
      have res := dedupEdgesAndIdx rawDarts 0 0 0;
      res.2.1 = 0 + res.1.length ∧
        (∀ e ∈ res.1,
            (∃ rd ∈ rawDarts, e = canonPair rd.d) ∧
              e.1 < 32 ∧ e.2 < 32 ∧ e.1 ≤ e.2) ∧
          (∀ rd ∈ rawDarts,
              bitTest 0 (pairKey (canonPair rd.d).1 (canonPair rd.d).2) = false →
                canonPair rd.d ∈ res.1) ∧
            res.1.Nodup ∧
              (0 + res.1.length < 255 →
                ∀ (u v : ℕ),
                  u < 32 →
                    v < 32 →
                      getByte res.2.2 (pairKey u v) =
                        if canonPair (u, v) ∈ res.1 then
                          0 + List.idxOf (canonPair (u, v)) res.1 + 1
                        else getByte 0 (pairKey u v))) →
    (edges.length = nEd) →
    (
      ∀ (u v : ℕ),
        u < 32 →
          v < 32 →
            getByte edgeIdxNat (pairKey u v) =
              if canonPair (u, v) ∈ edges then
                List.idxOf (canonPair (u, v)) edges + 1
              else 0) →
    ∀ {d : ℕ × ℕ},
      d ∈ g.darts →
        let ei :=
          ((edgeIdxNat.shiftRight ((pairKey d.1 d.2).shiftLeft 3)).land 255).sub
            1;
        ei < nEd ∧
          baseYe.add ei < nVars ∧
            (let e := edges.getD ei (0, 0);
              e.1 = d.1 ∧ e.2 = d.2 ∨ e.1 = d.2 ∧ e.2 = d.1) ∧
              denseVal st dgc0 (baseYe.add ei) =
                dist (st.ctx.h d.1) (st.ctx.h d.2) := by
  intro g rawDarts elems edRes edges nEd edgeIdxNat nE nF nD baseLn baseRho baseYe baseSol baseTau
    baseAz baseRh nVars dgc0 allDarts hfb_parts hsz_ok hallDarts_eq hd_lt32 hedges_spec hedges_len
    hedges_getByte
  have hbLn : baseLn = nE := rfl
  have hbRho : baseRho = baseLn + nE := rfl
  have hbYe : baseYe = baseRho + nE := rfl
  have hbSol : baseSol = baseYe + nEd := rfl
  have hbTau : baseTau = baseSol + nF := rfl
  have hbAz : baseAz = baseTau + nF := rfl
  have hbRh : baseRh = baseAz + nD := rfl
  have hnVars : nVars = baseRh + nD := rfl
  intro d hd
  have hda : d ∈ allDarts := hallDarts_eq ▸ hd
  have hdlt := hd_lt32 d hda
  obtain ⟨rd, hrd, hdeq⟩ := List.mem_map.mp hda
  have hcm : canonPair d ∈ edges := by
    rw [← hdeq]; exact hedges_spec.2.2.1 rd hrd (bitTest_zero _)
  have hgb := hedges_getByte d.1 d.2 hdlt.1 hdlt.2
  rw [ite_eq_left hcm] at hgb
  have hei_eq : Nat.sub (Nat.land (Nat.shiftRight edgeIdxNat (Nat.shiftLeft (pairKey d.1 d.2) 3))
    255) 1 =
      edges.idxOf (canonPair d) := by
    change Nat.sub (getByte edgeIdxNat (pairKey d.1 d.2)) 1 = _
    rw [hgb, nat_sub_eq]; exact Nat.add_sub_cancel _ 1
  have hei_lt_e : edges.idxOf (canonPair d) < edges.length := List.idxOf_lt_length_iff.mpr hcm
  have hei_lt : edges.idxOf (canonPair d) < nEd := hedges_len ▸ hei_lt_e
  have he_eq : edges.getD (edges.idxOf (canonPair d)) (0, 0) = canonPair d := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hei_lt_e, Option.getD_some,
      List.getElem_idxOf]
  dsimp only; rw [hei_eq]
  refine ⟨hei_lt, by simp only [nat_add_eq]; omega, by rw [he_eq]; exact canonPair_spec d, ?_⟩
  unfold denseVal; dsimp only [dgc0, assembleDenseCache]; simp only [nat_add_eq]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by
    omega)]
  have hsub : baseYe + edges.idxOf (canonPair d) - baseYe = edges.idxOf (canonPair d) := by omega
  change dist (st.ctx.h (edges.getD (baseYe + edges.idxOf (canonPair d) - baseYe) (0, 0)).1)
      (st.ctx.h (edges.getD (baseYe + edges.idxOf (canonPair d) - baseYe) (0, 0)).2) = _
  rw [hsub, he_eq]
  rcases canonPair_spec d with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, dist_comm]

private theorem solidAngleIndexValue {fs : DenseFaceState} {st : LpGeoState} :
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    let elems := elementsOfFacesFast fs.faces
    let edRes := dedupEdgesAndIdx rawDarts 0 0 0
    let nEd := edRes.2.1
    let nE := elems.length
    let nF := fs.faces.length
    let nD := rawDarts.length
    let baseLn := nE
    let baseRho := Nat.add baseLn nE
    let baseYe := Nat.add baseRho nE
    let baseSol := Nat.add baseYe nEd
    let baseTau := Nat.add baseSol nF
    let baseAz := Nat.add baseTau nF
    let baseRh := Nat.add baseAz nD
    let nVars := Nat.add baseRh nD
    let dgc0 := assembleDenseCache fs rawDarts elems edRes
    (nF < 32 ∧ ∀ f ∈ fs.faces, 0 < f.length ∧ ∀ x ∈ f, x < 32) →
    (nE ≤ 31 ∧ nEd ≤ 63 ∧ nD ≤ 127 ∧ nVars ≤ 512) →
    ∀ {fi : ℕ},
      fi < nF →
        baseSol.add fi < nVars ∧
          denseVal st dgc0 (baseSol.add fi) =
            st.ctx.P (LpVarX.inl (LpVar.sol fi)) := by
  intro rawDarts elems edRes nEd nE nF nD baseLn baseRho baseYe baseSol baseTau baseAz baseRh
    nVars dgc0 hfb_parts hsz_ok
  have hbLn : baseLn = nE := rfl
  have hbRho : baseRho = baseLn + nE := rfl
  have hbYe : baseYe = baseRho + nE := rfl
  have hbSol : baseSol = baseYe + nEd := rfl
  have hbTau : baseTau = baseSol + nF := rfl
  have hbAz : baseAz = baseTau + nF := rfl
  have hbRh : baseRh = baseAz + nD := rfl
  have hnVars : nVars = baseRh + nD := rfl
  intro fi hfi
  refine ⟨by simp only [nat_add_eq]; omega, ?_⟩
  unfold denseVal; dsimp only [dgc0, assembleDenseCache]; simp only [nat_add_eq]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by
    omega), ite_eq_left (by omega)]
  change st.ctx.P (.inl (.sol (baseSol + fi - baseSol))) = _
  rw [show baseSol + fi - baseSol = fi by omega]

private theorem faceScoreIndexValue {fs : DenseFaceState} {st : LpGeoState} :
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    let elems := elementsOfFacesFast fs.faces
    let edRes := dedupEdgesAndIdx rawDarts 0 0 0
    let nEd := edRes.2.1
    let nE := elems.length
    let nF := fs.faces.length
    let nD := rawDarts.length
    let baseLn := nE
    let baseRho := Nat.add baseLn nE
    let baseYe := Nat.add baseRho nE
    let baseSol := Nat.add baseYe nEd
    let baseTau := Nat.add baseSol nF
    let baseAz := Nat.add baseTau nF
    let baseRh := Nat.add baseAz nD
    let nVars := Nat.add baseRh nD
    let dgc0 := assembleDenseCache fs rawDarts elems edRes
    (nF < 32 ∧ ∀ f ∈ fs.faces, 0 < f.length ∧ ∀ x ∈ f, x < 32) →
    (nE ≤ 31 ∧ nEd ≤ 63 ∧ nD ≤ 127 ∧ nVars ≤ 512) →
    ∀ {fi : ℕ},
      fi < nF →
        baseTau.add fi < nVars ∧
          denseVal st dgc0 (baseTau.add fi) =
            st.ctx.P (LpVarX.inl (LpVar.tau fi)) := by
  intro rawDarts elems edRes nEd nE nF nD baseLn baseRho baseYe baseSol baseTau baseAz baseRh
    nVars dgc0 hfb_parts hsz_ok
  have hbLn : baseLn = nE := rfl
  have hbRho : baseRho = baseLn + nE := rfl
  have hbYe : baseYe = baseRho + nE := rfl
  have hbSol : baseSol = baseYe + nEd := rfl
  have hbTau : baseTau = baseSol + nF := rfl
  have hbAz : baseAz = baseTau + nF := rfl
  have hbRh : baseRh = baseAz + nD := rfl
  have hnVars : nVars = baseRh + nD := rfl
  intro fi hfi
  refine ⟨by simp only [nat_add_eq]; omega, ?_⟩
  unfold denseVal; dsimp only [dgc0, assembleDenseCache]; simp only [nat_add_eq]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by
    omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  change st.ctx.P (.inl (.tau (baseTau + fi - baseTau))) = _
  rw [show baseTau + fi - baseTau = fi by omega]

private theorem azimuthIndexValue {fs : DenseFaceState} {st : LpGeoState} :
    let g := st.ctx.gdata
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    let elems := elementsOfFacesFast fs.faces
    let edRes := dedupEdgesAndIdx rawDarts 0 0 0
    let nEd := edRes.2.1
    let nE := elems.length
    let nF := fs.faces.length
    let nD := rawDarts.length
    let baseLn := nE
    let baseRho := Nat.add baseLn nE
    let baseYe := Nat.add baseRho nE
    let baseSol := Nat.add baseYe nEd
    let baseTau := Nat.add baseSol nF
    let baseAz := Nat.add baseTau nF
    let baseRh := Nat.add baseAz nD
    let nVars := Nat.add baseRh nD
    let dgc0 := assembleDenseCache fs rawDarts elems edRes
    (nF < 32 ∧ ∀ f ∈ fs.faces, 0 < f.length ∧ ∀ x ∈ f, x < 32) →
    (nE ≤ 31 ∧ nEd ≤ 63 ∧ nD ≤ 127 ∧ nVars ≤ 512) →
    ∀ {di : ℕ},
      di < nD →
        baseAz.add di < nVars ∧
          denseVal st dgc0 (baseAz.add di) =
            st.ctx.P (LpVarX.inl (LpVar.azim (dr g di))) := by
  intro g rawDarts elems edRes nEd nE nF nD baseLn baseRho baseYe baseSol baseTau baseAz baseRh
    nVars dgc0 hfb_parts hsz_ok
  have hbLn : baseLn = nE := rfl
  have hbRho : baseRho = baseLn + nE := rfl
  have hbYe : baseYe = baseRho + nE := rfl
  have hbSol : baseSol = baseYe + nEd := rfl
  have hbTau : baseTau = baseSol + nF := rfl
  have hbAz : baseAz = baseTau + nF := rfl
  have hbRh : baseRh = baseAz + nD := rfl
  have hnVars : nVars = baseRh + nD := rfl
  intro di hdi
  refine ⟨by simp only [nat_add_eq]; omega, ?_⟩
  unfold denseVal; dsimp only [dgc0, assembleDenseCache]; simp only [nat_add_eq]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by
    omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  change st.ctx.P (.inl (.azim (dr st.ctx.gdata (baseAz + di - baseAz)))) = _
  rw [show baseAz + di - baseAz = di by omega]

private theorem rhazimuthIndexValue {fs : DenseFaceState} {st : LpGeoState} :
    let g := st.ctx.gdata
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    let elems := elementsOfFacesFast fs.faces
    let edRes := dedupEdgesAndIdx rawDarts 0 0 0
    let nEd := edRes.2.1
    let nE := elems.length
    let nF := fs.faces.length
    let nD := rawDarts.length
    let baseLn := nE
    let baseRho := Nat.add baseLn nE
    let baseYe := Nat.add baseRho nE
    let baseSol := Nat.add baseYe nEd
    let baseTau := Nat.add baseSol nF
    let baseAz := Nat.add baseTau nF
    let baseRh := Nat.add baseAz nD
    let nVars := Nat.add baseRh nD
    let dgc0 := assembleDenseCache fs rawDarts elems edRes
    (nF < 32 ∧ ∀ f ∈ fs.faces, 0 < f.length ∧ ∀ x ∈ f, x < 32) →
    (nE ≤ 31 ∧ nEd ≤ 63 ∧ nD ≤ 127 ∧ nVars ≤ 512) →
    ∀ {di : ℕ},
      di < nD →
        baseRh.add di < nVars ∧
          denseVal st dgc0 (baseRh.add di) =
            st.ctx.P (LpVarX.inl (LpVar.rhazim (dr g di))) := by
  intro g rawDarts elems edRes nEd nE nF nD baseLn baseRho baseYe baseSol baseTau baseAz baseRh
    nVars dgc0 hfb_parts hsz_ok
  have hbLn : baseLn = nE := rfl
  have hbRho : baseRho = baseLn + nE := rfl
  have hbYe : baseYe = baseRho + nE := rfl
  have hbSol : baseSol = baseYe + nEd := rfl
  have hbTau : baseTau = baseSol + nF := rfl
  have hbAz : baseAz = baseTau + nF := rfl
  have hbRh : baseRh = baseAz + nD := rfl
  have hnVars : nVars = baseRh + nD := rfl
  intro di hdi
  refine ⟨by simp only [nat_add_eq]; omega, ?_⟩
  unfold denseVal; dsimp only [dgc0, assembleDenseCache]; simp only [nat_add_eq]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by
    omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left
    (by omega)]
  change st.ctx.P (.inl (.rhazim (dr st.ctx.gdata (baseRh + di - baseRh)))) = _
  rw [show baseRh + di - baseRh = di by omega]

private theorem indexedDart_eq {fs : DenseFaceState} {st : LpGeoState} :
    let g := st.ctx.gdata
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    let allDarts := rawDarts.map (fun rd => rd.d)
    (allDarts = g.darts) →
    ∀ (m : ℕ) (hm : m < rawDarts.length), dr g m = rawDarts[m].d := by
  intro g rawDarts allDarts hallDarts_eq m hm
  have hm_a : m < allDarts.length := by simpa [allDarts] using hm
  have hm_g : m < g.darts.length := hallDarts_eq ▸ hm_a
  unfold dr
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_g, Option.getD_some]
  have h := congrArg (fun l => l[m]?) hallDarts_eq
  rw [List.getElem?_eq_getElem hm_a, List.getElem?_eq_getElem hm_g] at h
  have h' := (Option.some.inj h).symm
  simpa [allDarts] using h'

private theorem dartVertices_mem_elements {fs : DenseFaceState} {st : LpGeoState} :
    let g := st.ctx.gdata
    let elems := elementsOfFacesFast fs.faces
    (g = { faces := fs.faces }) →
    (elems = elementsOfFaces fs.faces) →
    ∀ {d : ℕ × ℕ}, d ∈ g.darts → d.1 ∈ elems ∧ d.2 ∈ elems := by
  intro g elems hgdata helems_fast d hd
  obtain ⟨ps, hps, hdm⟩ := List.mem_flatten.mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hps
  have hff : f ∈ fs.faces := by rw [hgdata] at hf; exact hf
  unfold GraphData.listPairs at hdm
  have hp := List.of_mem_zip hdm
  have hm1 : d.1 ∈ fs.faces.flatten := List.mem_flatten.mpr ⟨f, hff, hp.1⟩
  have hm2 : d.2 ∈ fs.faces.flatten := List.mem_flatten.mpr ⟨f, hff, by
    cases f with
    | nil => simp [GraphData.rot1] at hp
    | cons a t =>
      simp only [GraphData.rot1, List.mem_append, List.mem_singleton] at hp
      rcases hp.2 with ht | rfl
      · exact List.mem_cons_of_mem _ ht
      · exact List.mem_cons_self ..⟩
  have hmem_go : ∀ (l : List Nat) (x : Nat), x ∈ l → x ∈ Core.elementsGo l := by
    intro l; induction l with
    | nil => intro _ h; cases h
    | cons a tl ih =>
      intro x hx; unfold Core.elementsGo
      by_cases hc : tl.contains a = true
      · rw [ite_eq_left hc]
        rcases List.mem_cons.mp hx with rfl | htl
        · exact ih x (List.contains_iff_mem.mp hc)
        · exact ih x htl
      · rw [ite_eq_right hc]
        rcases List.mem_cons.mp hx with rfl | htl
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih x htl)
  rw [helems_fast]; exact ⟨hmem_go _ _ hm1, hmem_go _ _ hm2⟩

private theorem filteredDarts_eq {fs : DenseFaceState} {st : LpGeoState} :
    let g := st.ctx.gdata
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    (g = { faces := fs.faces }) →
    ∀ (k : ℕ),
      List.map (fun rd => rd.d)
          (List.filter (fun rd => rd.flen.beq k) rawDarts) =
        g.dartsK k := by
  intro g rawDarts hgdata k
  have hgo : ∀ (fi0 di0 : Nat) (fs' : List (List Nat)),
      ((buildRawDartsAll fi0 di0 fs').filter (fun rd => Nat.beq rd.flen k)).map (fun rd => rd.d) =
      ((fs'.zip (fs'.map Core.listPairs)).filterMap (fun p => if p.1.length == k then some p.2
        else none)).flatten := by
    intro fi0 di0 fs'
    induction fs' generalizing fi0 di0 with
    | nil => rfl
    | cons f rest ih =>
      rw [buildRawDartsAll_cons]
      simp only [List.filter_append, List.map_append, List.map_cons,
        List.zip_cons_cons, List.filterMap_cons, ih]
      have hs := buildRawDartsFace_spec fi0 f.length (Core.listPairs f) di0 (listPairs_length_eq
        f).symm
      have hall_fl : ∀ rd ∈ buildRawDartsFace fi0 f.length (Core.listPairs f) di0, rd.flen =
        f.length := by
        intro rd hrd
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrd
        exact (hs.2 j (by omega)).2.2.2.1
      by_cases hf : f.length = k
      · rw [ite_eq_left (beq_iff_eq.mpr hf)]
        have hfilt : (buildRawDartsFace fi0 f.length (Core.listPairs f) di0).filter (fun rd =>
          Nat.beq rd.flen k) =
            buildRawDartsFace fi0 f.length (Core.listPairs f) di0 :=
          List.filter_eq_self.mpr (fun rd hrd => Nat.beq_eq.mpr ((hall_fl rd hrd).trans hf))
        rw [hfilt]; simp only [List.flatten_cons]
        congr 1
        apply List.ext_getElem (by rw [List.length_map]; exact hs.1)
        intro j hj1 hj2; simp only [List.getElem_map]; exact (hs.2 j hj2).1
      · rw [ite_eq_right (by simp [beq_iff_eq, hf])]
        have hfilt : (buildRawDartsFace fi0 f.length (Core.listPairs f) di0).filter (fun rd =>
          Nat.beq rd.flen k) = [] :=
          List.filter_eq_nil_iff.mpr (fun rd hrd => by simp [Nat.beq_eq, hall_fl rd hrd, hf])
        rw [hfilt]; rfl
  rw [hgo 0 0 fs.faces]; unfold GraphData.dartsK GraphData.pairLists; rw [hgdata]; rfl

private theorem filteredRawDartSpec {fs : DenseFaceState} {st : LpGeoState} :
    let g := st.ctx.gdata
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    let nF := fs.faces.length
    let nD := rawDarts.length
    let allDarts := rawDarts.map (fun rd => rd.d)
    (st.ctx.L = fs.faces) →
    (g = { faces := fs.faces }) →
    (allDarts = g.darts) →
    (RawDartIndexSpec g 0 0 fs.faces) →
    (∀ (m : ℕ) (hm : m < rawDarts.length), dr g m = rawDarts[m].d) →
    (
      ∀ (k : ℕ),
        List.map (fun rd => rd.d)
            (List.filter (fun rd => rd.flen.beq k) rawDarts) =
          g.dartsK k) →
    (
      ∀ (k : ℕ),
        (List.filter (fun rd => rd.flen.beq k) rawDarts).length =
          (g.dartsK k).length) →
    ∀ (k i : ℕ)
      (hi : i < (List.filter (fun rd => rd.flen.beq k) rawDarts).length),
      let rd := (List.filter (fun rd => rd.flen.beq k) rawDarts)[i];
      rd.d = dk g k i ∧
        rd.d ∈ g.darts ∧
          rd.fi = g.faceOf rd.d ∧
            rd.fi < nF ∧
              rd.nextD = g.nextDart rd.d ∧
                rd.prevD = g.prevDart rd.d ∧
                  rd.di < nD ∧
                    dr g rd.di = rd.d ∧
                      rd.nextDi < nD ∧
                        dr g rd.nextDi = rd.nextD ∧
                          rd.prevDi < nD ∧ dr g rd.prevDi = rd.prevD := by
  intro g rawDarts nF nD allDarts hfaces hgdata hallDarts_eq hraw_spec hdr_eq hdk_align hdk_len k
    i hi
  have hmem_f : (rawDarts.filter (fun rd => Nat.beq rd.flen k))[i] ∈ rawDarts :=
    (List.mem_filter.mp (List.getElem_mem hi)).1
  obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem hmem_f
  have hr := hraw_spec.2 m hm
  have hd_flat : (fs.faces.map Core.listPairs).flatten[m]'(by
      rw [← buildRawDartsAll_length 0 0]
      exact hm) = rawDarts[m].d :=
    hr.1.symm
  rw [hd_flat] at hr
  have hd_eq : (rawDarts.filter (fun rd => Nat.beq rd.flen k))[i].d = dk g k i := by
    have hi' : i < (g.dartsK k).length := by rw [← hdk_len k]; exact hi
    have hi_m : i < ((rawDarts.filter (fun rd => Nat.beq rd.flen k)).map (fun rd => rd.d)).length
      := by
      simpa [List.length_map] using hi
    unfold dk; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    have h := congrArg (fun l => l[i]?) (hdk_align k)
    rw [List.getElem?_eq_getElem hi_m, List.getElem?_eq_getElem hi'] at h
    simpa only [List.getElem_map] using Option.some.inj h
  have hda : rawDarts[m].d ∈ g.darts := by
    rw [← hallDarts_eq]; exact List.mem_map.mpr ⟨rawDarts[m], List.getElem_mem hm, rfl⟩
  have hdr_m : dr g m = rawDarts[m].d := hdr_eq m hm
  have hnxt_di_lt : rawDarts[m].nextDi < nD := by
    have h1 : rawDarts[m].nextDi < 0 + rawDarts.length := hr.2.2.2.2.2.2.2.2.2.2.1
    have h2 : nD = rawDarts.length := rfl
    omega
  have hprv_di_lt : rawDarts[m].prevDi < nD := by
    have h1 : rawDarts[m].prevDi < 0 + rawDarts.length := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 : nD = rawDarts.length := rfl
    omega
  have hnxt_dr : dr g rawDarts[m].nextDi = rawDarts[m].nextD := by
    have hg_d : g.darts = (fs.faces.map Core.listPairs).flatten := by
      change (g.faces.map GraphData.listPairs).flatten = _; rw [hgdata]; rfl
    unfold dr; rw [hg_d]; simpa [Nat.sub_zero] using hr.2.2.2.2.2.2.2.2.2.2.2.1
  have hprv_dr : dr g rawDarts[m].prevDi = rawDarts[m].prevD := by
    have hg_d : g.darts = (fs.faces.map Core.listPairs).flatten := by
      change (g.faces.map GraphData.listPairs).flatten = _; rw [hgdata]; rfl
    unfold dr; rw [hg_d]; simpa [Nat.sub_zero] using hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only at hr ⊢
  rw [hmeq] at hr hda hdr_m hnxt_di_lt hprv_di_lt hnxt_dr hprv_dr
  refine ⟨hd_eq, hda, hr.2.2.1, by rw [hgdata] at hr; exact hr.2.2.2.1,
    hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, by rw [hr.2.1]; simpa using hm,
    by rw [hr.2.1, Nat.zero_add]; exact hdr_m,
    hnxt_di_lt, hnxt_dr, hprv_di_lt, hprv_dr⟩

private theorem cacheEdgeClasses {fs : DenseFaceState} :
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    let elems := elementsOfFacesFast fs.faces
    let edRes := dedupEdgesAndIdx rawDarts 0 0 0
    let edges := edRes.1
    let dgc0 := assembleDenseCache fs rawDarts elems edRes
    let supMask := buildPairListMask fs.supEdges 0
    let flatMask := buildPairListMask fs.flatEdges 0
    (
      have res := dedupEdgesAndIdx rawDarts 0 0 0;
      res.2.1 = 0 + res.1.length ∧
        (∀ e ∈ res.1,
            (∃ rd ∈ rawDarts, e = canonPair rd.d) ∧
              e.1 < 32 ∧ e.2 < 32 ∧ e.1 ≤ e.2) ∧
          (∀ rd ∈ rawDarts,
              bitTest 0 (pairKey (canonPair rd.d).1 (canonPair rd.d).2) = false →
                canonPair rd.d ∈ res.1) ∧
            res.1.Nodup ∧
              (0 + res.1.length < 255 →
                ∀ (u v : ℕ),
                  u < 32 →
                    v < 32 →
                      getByte res.2.2 (pairKey u v) =
                        if canonPair (u, v) ∈ res.1 then
                          0 + List.idxOf (canonPair (u, v)) res.1 + 1
                        else getByte 0 (pairKey u v))) →
    (
      ∀ (d : ℕ × ℕ),
        d.1 < 32 →
          d.2 < 32 →
            (if (!(!supMask.beq 0 || !flatMask.beq 0)) = true then 0
              else
                if bitTest supMask (pairKey d.1 d.2) = true then 2
                else if bitTest flatMask (pairKey d.1 d.2) = true then 1 else 0) =
              edgeClass fs d) →
    dgc0.edgeClasses = List.map (fun e => edgeClass fs e) edges := by
  intro rawDarts elems edRes edges dgc0 supMask flatMask hedges_spec heCls_eq
  change (if !(!Nat.beq supMask 0 || !Nat.beq flatMask 0) then edges.map (fun _ => 0) else _) =
    _
  by_cases hhas : (!Nat.beq supMask 0 || !Nat.beq flatMask 0) = true
  · simp only [hhas, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    apply List.map_congr_left
    intro e he
    have helt := hedges_spec.2.1 e he
    exact heCls_eq e helt.2.1 helt.2.2.1
  · simp only [Bool.eq_false_iff.mpr hhas, Bool.not_false, ↓reduceIte]
    apply List.map_congr_left
    intro e he
    have helt := hedges_spec.2.1 e he
    have h := heCls_eq e helt.2.1 helt.2.2.1
    simp only [Bool.eq_false_iff.mpr hhas, Bool.not_false, ↓reduceIte] at h
    exact h

private theorem cacheEdgesMembership {fs : DenseFaceState} {st : LpGeoState} :
    let g := st.ctx.gdata
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    let elems := elementsOfFacesFast fs.faces
    let edRes := dedupEdgesAndIdx rawDarts 0 0 0
    let edges := edRes.1
    let nEd := edRes.2.1
    let dgc0 := assembleDenseCache fs rawDarts elems edRes
    let allDarts := rawDarts.map (fun rd => rd.d)
    (allDarts = g.darts) →
    (
      have res := dedupEdgesAndIdx rawDarts 0 0 0;
      res.2.1 = 0 + res.1.length ∧
        (∀ e ∈ res.1,
            (∃ rd ∈ rawDarts, e = canonPair rd.d) ∧
              e.1 < 32 ∧ e.2 < 32 ∧ e.1 ≤ e.2) ∧
          (∀ rd ∈ rawDarts,
              bitTest 0 (pairKey (canonPair rd.d).1 (canonPair rd.d).2) = false →
                canonPair rd.d ∈ res.1) ∧
            res.1.Nodup ∧
              (0 + res.1.length < 255 →
                ∀ (u v : ℕ),
                  u < 32 →
                    v < 32 →
                      getByte res.2.2 (pairKey u v) =
                        if canonPair (u, v) ∈ res.1 then
                          0 + List.idxOf (canonPair (u, v)) res.1 + 1
                        else getByte 0 (pairKey u v))) →
    (edges.length = nEd) →
    ∀ (ei : ℕ),
    (ei < dgc0.nEd) →
    ∃ d ∈ st.ctx.gdata.darts,
      let e := dgc0.edges.getD ei (0, 0);
      e.1 = d.1 ∧ e.2 = d.2 ∨ e.1 = d.2 ∧ e.2 = d.1 := by
  intro g rawDarts elems edRes edges nEd dgc0 allDarts hallDarts_eq hedges_spec hedges_len ei hei
  have hei' : ei < edges.length := hedges_len.symm ▸ hei
  have hmem : edges[ei] ∈ edges := List.getElem_mem hei'
  obtain ⟨⟨rd, hrd, heq⟩, _⟩ := hedges_spec.2.1 _ hmem
  have hda : rd.d ∈ g.darts := by rw [← hallDarts_eq]; exact List.mem_map.mpr ⟨rd, hrd, rfl⟩
  refine ⟨rd.d, hda, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hei', Option.getD_some, heq]
  exact canonPair_spec rd.d

private theorem cacheEdgeIndexSpec {fs : DenseFaceState} :
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    let elems := elementsOfFacesFast fs.faces
    let edRes := dedupEdgesAndIdx rawDarts 0 0 0
    let edges := edRes.1
    let nEd := edRes.2.1
    let edgeIdxNat := edRes.2.2
    let dgc0 := assembleDenseCache fs rawDarts elems edRes
    (edges.length = nEd) →
    (
      ∀ (u v : ℕ),
        u < 32 →
          v < 32 →
            getByte edgeIdxNat (pairKey u v) =
              if canonPair (u, v) ∈ edges then
                List.idxOf (canonPair (u, v)) edges + 1
              else 0) →
    ∀ {u : ℕ},
    ∀ {v : ℕ},
    ∀ {ei : ℕ},
    (u < 32) →
    (v < 32) →
    (findEdgeIdx dgc0 u v = some ei) →
    ei < dgc0.nEd ∧
      let e := dgc0.edges.getD ei (0, 0);
      e.1 = u ∧ e.2 = v ∨ e.1 = v ∧ e.2 = u := by
  intro rawDarts elems edRes edges nEd edgeIdxNat dgc0 hedges_len hedges_getByte u v ei hu hv
    hfind
  unfold findEdgeIdx at hfind
  rw [ite_eq_left (by simp [Nat.blt_eq, hu, hv])] at hfind
  dsimp only at hfind
  have hgb := hedges_getByte u v hu hv
  change (if Nat.beq (getByte edgeIdxNat (pairKey u v)) 0 then none else some (Nat.sub
    (getByte edgeIdxNat (pairKey u v)) 1)) = some ei at hfind
  rw [hgb] at hfind
  by_cases hcm : canonPair (u, v) ∈ edges
  · rw [ite_eq_left hcm] at hfind
    have hne0 : Nat.beq (edges.idxOf (canonPair (u, v)) + 1) 0 = false :=
      beq_false_of_ne (Nat.succ_ne_zero _)
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, nat_sub_eq] at hfind
    have hei_eq : ei = edges.idxOf (canonPair (u, v)) := by omega
    subst hei_eq
    have hei_lt : edges.idxOf (canonPair (u, v)) < edges.length :=
      List.idxOf_lt_length_iff.mpr hcm
    have hlt : edges.idxOf (canonPair (u, v)) < nEd := hedges_len ▸ hei_lt
    refine ⟨hlt, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hei_lt, Option.getD_some,
      List.getElem_idxOf]
    exact canonPair_spec (u, v)
  · rw [ite_eq_right hcm] at hfind; simp at hfind

private theorem cacheRawPairSpec {fs : DenseFaceState} {st : LpGeoState} :
    let g := st.ctx.gdata
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    let elems := elementsOfFacesFast fs.faces
    let edRes := dedupEdgesAndIdx rawDarts 0 0 0
    let dgc0 := assembleDenseCache fs rawDarts elems edRes
    let allDarts := rawDarts.map (fun rd => rd.d)
    (g = { faces := fs.faces }) →
    (allDarts = g.darts) →
    (RawDartIndexSpec g 0 0 fs.faces) →
    (
      ∀ rd ∈ rawDarts,
        rd.d.1 < 32 ∧
          rd.d.2 < 32 ∧
            rd.di < 128 ∧
              rd.fi < 32 ∧ rd.flen < 128 ∧ rd.nextD.2 < 32 ∧ rd.prevD.1 < 32) →
    (
      ∀ (u v : ℕ),
        u < 32 →
          v < 32 →
            getRawPairWord (buildRawPairNat rawDarts 0) u v =
              match List.find? (fun rd => decide (rd.d = (u, v))) rawDarts with
              | some rd => packRawDart rd
              | none => getWord32 0 (pairKey u v)) →
    ∀ {u : ℕ},
    ∀ {v : ℕ},
    (u < 32) →
    (v < 32) →
    ((getRawPairWord dgc0.rawPairNat u v).land 1 = 1) →
    (u, v) ∈ st.ctx.gdata.darts ∧
      ((getRawPairWord dgc0.rawPairNat u v).shiftRight 8).land 31 =
          st.ctx.gdata.faceOf (u, v) ∧
        ((getRawPairWord dgc0.rawPairNat u v).shiftRight 8).land 31 < dgc0.nF ∧
          ((getRawPairWord dgc0.rawPairNat u v).shiftRight 13).land 127 =
              (st.ctx.gdata.faces.getD (st.ctx.gdata.faceOf (u, v)) []).length ∧
            ((getRawPairWord dgc0.rawPairNat u v).shiftRight 20).land 31 =
                (st.ctx.gdata.nextDart (u, v)).2 ∧
              ((getRawPairWord dgc0.rawPairNat u v).shiftRight 25).land 31 =
                  (st.ctx.gdata.prevDart (u, v)).1 ∧
                (st.ctx.gdata.nextDart (u, v)).1 = v ∧
                  (st.ctx.gdata.prevDart (u, v)).2 = u := by
  intro g rawDarts elems edRes dgc0 allDarts hgdata hallDarts_eq hraw_spec hrd_pack_bounds
    hrawPair u v hu hv hbit
  have hget := hrawPair u v hu hv
  change (getRawPairWord (buildRawPairNat rawDarts 0) u v).land 1 = 1 at hbit
  cases hf : rawDarts.find? (fun x => decide (x.d = (u, v))) with
  | none =>
    rw [hf, getWord32_zero] at hget
    rw [hget] at hbit; simp at hbit
  | some rd' =>
    rw [hf] at hget
    have hdeq : rd'.d = (u, v) := of_decide_eq_true (by simpa using List.find?_some hf)
    obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hf)
    subst hmeq
    have hr := hraw_spec.2 m hm
    have hd_flat : (fs.faces.map Core.listPairs).flatten[m]'(by
        rw [← buildRawDartsAll_length 0 0]
        exact hm) = rawDarts[m].d :=
      hr.1.symm
    rw [hd_flat] at hr
    have hda : (u, v) ∈ g.darts := by
      rw [← hallDarts_eq, ← hdeq]; exact List.mem_map.mpr ⟨rawDarts[m], List.getElem_mem hm,
        rfl⟩
    have hb := hrd_pack_bounds rawDarts[m] (List.getElem_mem hm)
    have hunp := packRawDart_unpack rawDarts[m] hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1
      hb.2.2.2.2.2.1 hb.2.2.2.2.2.2
    rw [hget, hunp.2.2.1, hunp.2.2.2.1, hunp.2.2.2.2.1, hunp.2.2.2.2.2]
    refine ⟨hda, by rw [← hdeq]; exact hr.2.2.1, by rw [hgdata] at hr; exact hr.2.2.2.1,
      by rw [← hdeq, ← hr.2.2.1]; exact hr.2.2.2.2.1,
      by rw [← hdeq, ← hr.2.2.2.2.2.1],
      by rw [← hdeq, ← hr.2.2.2.2.2.2.1],
      by rw [← hdeq, ← hr.2.2.2.2.2.1]; simpa [hdeq] using hr.2.2.2.2.2.2.2.1,
      by rw [← hdeq, ← hr.2.2.2.2.2.2.1]; simpa [hdeq] using hr.2.2.2.2.2.2.2.2.1⟩

private theorem cacheNodeInfoSpec {fs : DenseFaceState} {st : LpGeoState} :
    let g := st.ctx.gdata
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    let elems := elementsOfFacesFast fs.faces
    let edRes := dedupEdgesAndIdx rawDarts 0 0 0
    let nEd := edRes.2.1
    let nE := elems.length
    let nF := fs.faces.length
    let nD := rawDarts.length
    let baseLn := nE
    let baseRho := Nat.add baseLn nE
    let baseYe := Nat.add baseRho nE
    let baseSol := Nat.add baseYe nEd
    let baseTau := Nat.add baseSol nF
    let baseAz := Nat.add baseTau nF
    let baseRh := Nat.add baseAz nD
    let nVars := Nat.add baseRh nD
    let dgc0 := assembleDenseCache fs rawDarts elems edRes
    let allDarts := rawDarts.map (fun rd => rd.d)
    (nF < 32 ∧ ∀ f ∈ fs.faces, 0 < f.length ∧ ∀ x ∈ f, x < 32) →
    (nE ≤ 31 ∧ nEd ≤ 63 ∧ nD ≤ 127 ∧ nVars ≤ 512) →
    (allDarts = g.darts) →
    (RawDartIndexSpec g 0 0 fs.faces) →
    (elems = g.elements) →
    (
      ∀ {di : ℕ},
        di < nD →
          baseAz.add di < nVars ∧
            denseVal st dgc0 (baseAz.add di) =
              st.ctx.P (LpVarX.inl (LpVar.azim (dr g di)))) →
    (
      ∀ {di : ℕ},
        di < nD →
          baseRh.add di < nVars ∧
            denseVal st dgc0 (baseRh.add di) =
              st.ctx.P (LpVarX.inl (LpVar.rhazim (dr g di)))) →
    (∀ (m : ℕ) (hm : m < rawDarts.length), dr g m = rawDarts[m].d) →
    CacheNodeInfoValid st dgc0 := by
  intro g rawDarts elems edRes nEd nE nF nD baseLn baseRho baseYe baseSol baseTau baseAz baseRh
    nVars dgc0 allDarts hfb_parts hsz_ok hallDarts_eq hraw_spec helems_eq hdv_az hdv_rh hdr_eq i
    hi
  have hbLn : baseLn = nE := rfl
  have hbRho : baseRho = baseLn + nE := rfl
  have hbYe : baseYe = baseRho + nE := rfl
  have hbSol : baseSol = baseYe + nEd := rfl
  have hbTau : baseTau = baseSol + nF := rfl
  have hbAz : baseAz = baseTau + nF := rfl
  have hbRh : baseRh = baseAz + nD := rfl
  have hnVars : nVars = baseRh + nD := rfl
  dsimp only [dgc0, assembleDenseCache] at hi
  rw [L8.ofList_getD2 _ _ (by rw [buildNodeInfosAux_length]; omega) (by
    rw [buildNodeInfosAux_length]
    exact hi)]
  rw [buildNodeInfosAux_getElem rawDarts baseLn baseRho baseAz baseRh 0 elems i hi]
  simp only [Nat.zero_add]
  have hv_eq : elems[i] = el g i := by
    unfold el; rw [← helems_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some]
  have hln_ev : denseVal st dgc0 (Nat.add baseLn i) = st.ctx.P (.inl (.ln (el g i))) := by
    unfold denseVal; dsimp only [dgc0, assembleDenseCache]; simp only [nat_add_eq]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show baseLn + i - baseLn = i by
      omega,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hv_eq]
  have hrho_ev : denseVal st dgc0 (Nat.add baseRho i) = st.ctx.P (.inl (.rho (el g i))) := by
    unfold denseVal; dsimp only [dgc0, assembleDenseCache]; simp only [nat_add_eq]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    change st.ctx.P (.inl (.rho (elems.getD (baseRho + i - baseRho) 0))) = _
    rw [show baseRho + i - baseRho = i by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some, hv_eq]
  have hyn_ev : denseVal st dgc0 i = st.ctx.P (.inl (.yn (el g i))) := by
    unfold denseVal; dsimp only [dgc0, assembleDenseCache]
    rw [ite_eq_left hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some, hv_eq]
  have hnds_map : ((rawDarts.filter (fun rd => Nat.beq rd.d.1 elems[i])).map (fun rd => rd.d))
    =
      g.nodeDarts (el g i) := by
    rw [hv_eq]; unfold GraphData.nodeDarts
    rw [← hallDarts_eq]; dsimp only [allDarts]
    rw [List.filter_map]; congr 1
  have hnds_az : ((rawDarts.filter (fun rd => Nat.beq rd.d.1 elems[i])).map
      (fun rd => Nat.add baseAz rd.di)).map (denseVal st dgc0) =
      (g.nodeDarts (el g i)).map (fun d => st.ctx.P (.inl (.azim d))) := by
    rw [← hnds_map, List.map_map, List.map_map]
    apply List.map_congr_left
    intro rd hrd
    obtain ⟨m, hm', rfl⟩ := List.getElem_of_mem (List.mem_filter.mp hrd).1
    have hr := hraw_spec.2 m hm'; dsimp only at hr
    have hdi : rawDarts[m].di = m := by simpa [rawDarts] using hr.2.1
    simp only [Function.comp_apply, hdi]
    rw [(hdv_az hm').2, hdr_eq m hm']
  have hnds_rh : ((rawDarts.filter (fun rd => Nat.beq rd.d.1 elems[i])).map
      (fun rd => Nat.add baseRh rd.di)).map (denseVal st dgc0) =
      (g.nodeDarts (el g i)).map (fun d => st.ctx.P (.inl (.rhazim d))) := by
    rw [← hnds_map, List.map_map, List.map_map]
    apply List.map_congr_left
    intro rd hrd
    obtain ⟨m, hm', rfl⟩ := List.getElem_of_mem (List.mem_filter.mp hrd).1
    have hr := hraw_spec.2 m hm'; dsimp only at hr
    have hdi : rawDarts[m].di = m := by simpa [rawDarts] using hr.2.1
    simp only [Function.comp_apply, hdi]
    rw [(hdv_rh hm').2, hdr_eq m hm']
  refine ⟨hv_eq, ?_, ?_, ?_, hyn_ev, hln_ev, hrho_ev, ?_, ?_, by rw [hnds_az], by rw [hnds_rh]⟩
  · change i < nVars
    omega
  · change baseLn + i < nVars
    omega
  · change baseRho + i < nVars
    omega
  · intro k hk; obtain ⟨rd, hrd, rfl⟩ := List.mem_map.mp hk
    obtain ⟨m, hm', rfl⟩ := List.getElem_of_mem (List.mem_filter.mp hrd).1
    have hr := hraw_spec.2 m hm'; dsimp only at hr
    have hdi : rawDarts[m].di = m := by simpa [rawDarts] using hr.2.1
    change Nat.add baseAz rawDarts[m].di < nVars
    simp only [nat_add_eq, hdi]
    omega
  · intro k hk; obtain ⟨rd, hrd, rfl⟩ := List.mem_map.mp hk
    obtain ⟨m, hm', rfl⟩ := List.getElem_of_mem (List.mem_filter.mp hrd).1
    have hr := hraw_spec.2 m hm'; dsimp only at hr
    have hdi : rawDarts[m].di = m := by simpa [rawDarts] using hr.2.1
    change Nat.add baseRh rawDarts[m].di < nVars
    simp only [nat_add_eq, hdi]
    omega

private theorem cacheFaceInfoSpec {fs : DenseFaceState} {st : LpGeoState} :
    let g := st.ctx.gdata
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    let elems := elementsOfFacesFast fs.faces
    let edRes := dedupEdgesAndIdx rawDarts 0 0 0
    let nEd := edRes.2.1
    let nE := elems.length
    let nF := fs.faces.length
    let nD := rawDarts.length
    let baseLn := nE
    let baseRho := Nat.add baseLn nE
    let baseYe := Nat.add baseRho nE
    let baseSol := Nat.add baseYe nEd
    let baseTau := Nat.add baseSol nF
    let baseAz := Nat.add baseTau nF
    let baseRh := Nat.add baseAz nD
    let nVars := Nat.add baseRh nD
    let dgc0 := assembleDenseCache fs rawDarts elems edRes
    let oldMask := buildBoolMask 0 fs.oldFlags 0
    (g = { faces := fs.faces }) →
    (nF < 32 ∧ ∀ f ∈ fs.faces, 0 < f.length ∧ ∀ x ∈ f, x < 32) →
    (nE ≤ 31 ∧ nEd ≤ 63 ∧ nD ≤ 127 ∧ nVars ≤ 512) →
    (RawDartIndexSpec g 0 0 fs.faces) →
    (∀ (fi : ℕ), bitTest oldMask fi = fs.oldFlags.getD fi false) →
    (
      ∀ {fi : ℕ},
        fi < nF →
          baseSol.add fi < nVars ∧
            denseVal st dgc0 (baseSol.add fi) =
              st.ctx.P (LpVarX.inl (LpVar.sol fi))) →
    (
      ∀ {fi : ℕ},
        fi < nF →
          baseTau.add fi < nVars ∧
            denseVal st dgc0 (baseTau.add fi) =
              st.ctx.P (LpVarX.inl (LpVar.tau fi))) →
    (
      ∀ {di : ℕ},
        di < nD →
          baseAz.add di < nVars ∧
            denseVal st dgc0 (baseAz.add di) =
              st.ctx.P (LpVarX.inl (LpVar.azim (dr g di)))) →
    (
      ∀ {di : ℕ},
        di < nD →
          baseRh.add di < nVars ∧
            denseVal st dgc0 (baseRh.add di) =
              st.ctx.P (LpVarX.inl (LpVar.rhazim (dr g di)))) →
    (∀ (m : ℕ) (hm : m < rawDarts.length), dr g m = rawDarts[m].d) →
    CacheFaceInfoValid st fs dgc0 := by
  intro g rawDarts elems edRes nEd nE nF nD baseLn baseRho baseYe baseSol baseTau baseAz baseRh
    nVars dgc0 oldMask hgdata hfb_parts hsz_ok hraw_spec holdMask_eq hdv_sol hdv_tau hdv_az hdv_rh
    hdr_eq i hi
  have hbLn : baseLn = nE := rfl
  have hbRho : baseRho = baseLn + nE := rfl
  have hbYe : baseYe = baseRho + nE := rfl
  have hbSol : baseSol = baseYe + nEd := rfl
  have hbTau : baseTau = baseSol + nF := rfl
  have hbAz : baseAz = baseTau + nF := rfl
  have hbRh : baseRh = baseAz + nD := rfl
  have hnVars : nVars = baseRh + nD := rfl
  rw [L8.ofList_getD2 _ _ (by rw [buildFaceInfosAux_length]; omega) (by
    rw [buildFaceInfosAux_length]
    exact hi)]
  rw [buildFaceInfosAux_getElem oldMask baseSol baseTau baseAz baseRh 0 0 fs.faces i hi]
  simp only [Nat.zero_add, holdMask_eq]
  have hf_eq : fs.faces[i] = g.faces.getD i [] := by
    rw [hgdata, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hpk_eq : Core.listPairs fs.faces[i] = pk g i := by
    rw [hf_eq, listPairs_eq_gd]; unfold pk GraphData.pairLists
    have hi' : i < g.faces.length := by rw [hgdata]; exact hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  set off := ((fs.faces.take i).map List.length).sum
  have hfl_eq : (Core.listPairs fs.faces[i]).length = fs.faces[i].length :=
    listPairs_length_eq _
  have hoff_get : ∀ (j : Nat) (hj : j < fs.faces[i].length),
      off + j < nD ∧ dr g (off + j) = (pk g i)[j]'(by rw [← hpk_eq, hfl_eq]; exact hj) := by
    intro j hj
    obtain ⟨hlt, heq⟩ := flatten_map_listPairs_getElem fs.faces i hi j (by
      rw [hfl_eq]
      exact hj)
    have hltD : off + j < nD := by rw [← buildRawDartsAll_length 0 0] at hlt; exact hlt
    refine ⟨hltD, ?_⟩
    rw [hdr_eq (off + j) hltD]
    have hr := hraw_spec.2 (off + j) hltD
    have h1 : rawDarts[off + j].d = (Core.listPairs fs.faces[i])[j]'(by rw [hfl_eq]; exact hj)
      :=
      hr.1.trans heq
    simpa [hpk_eq] using h1
  refine ⟨by rw [hf_eq], trivial, (hdv_sol hi).1, (hdv_tau hi).1, (hdv_sol hi).2, (hdv_tau
    hi).2,
    ?_, ?_, ?_, ?_⟩
  · intro k hk; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
    have hjlt : j < fs.faces[i].length := List.mem_range.mp hj
    have hlt := (hoff_get j hjlt).1
    change baseAz + off + j < nVars
    omega
  · intro k hk; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
    have hjlt : j < fs.faces[i].length := List.mem_range.mp hj
    have hlt := (hoff_get j hjlt).1
    change baseRh + off + j < nVars
    omega
  · congr 1
    rw [List.map_map]
    apply List.ext_getElem (by rw [List.length_map, List.length_range, List.length_map, ←
      hpk_eq, hfl_eq])
    intro j hj1 hj2
    have hjlt : j < fs.faces[i].length := by simpa using hj1
    obtain ⟨hlt, hdr⟩ := hoff_get j hjlt
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    have hadd : Nat.add (Nat.add baseAz off) j = Nat.add baseAz (off + j) := by
      simp only [nat_add_eq]
      omega
    change denseVal st dgc0 (Nat.add (Nat.add baseAz off) j) = _
    rw [hadd, (hdv_az hlt).2, hdr]
  · congr 1
    rw [List.map_map]
    apply List.ext_getElem (by rw [List.length_map, List.length_range, List.length_map, ←
      hpk_eq, hfl_eq])
    intro j hj1 hj2
    have hjlt : j < fs.faces[i].length := by simpa using hj1
    obtain ⟨hlt, hdr⟩ := hoff_get j hjlt
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    have hadd : Nat.add (Nat.add baseRh off) j = Nat.add baseRh (off + j) := by
      simp only [nat_add_eq]
      omega
    change denseVal st dgc0 (Nat.add (Nat.add baseRh off) j) = _
    rw [hadd, (hdv_rh hlt).2, hdr]

private theorem cacheDartInfoSpec {fs : DenseFaceState} {st : LpGeoState} :
    let g := st.ctx.gdata
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    let elems := elementsOfFacesFast fs.faces
    let edRes := dedupEdgesAndIdx rawDarts 0 0 0
    let edges := edRes.1
    let nEd := edRes.2.1
    let edgeIdxNat := edRes.2.2
    let nE := elems.length
    let nF := fs.faces.length
    let nD := rawDarts.length
    let baseLn := nE
    let baseRho := Nat.add baseLn nE
    let baseYe := Nat.add baseRho nE
    let baseSol := Nat.add baseYe nEd
    let baseTau := Nat.add baseSol nF
    let baseAz := Nat.add baseTau nF
    let baseRh := Nat.add baseAz nD
    let nVars := Nat.add baseRh nD
    let dgc0 := assembleDenseCache fs rawDarts elems edRes
    let allDarts := rawDarts.map (fun rd => rd.d)
    let nmRes := buildNodeIdxAndMask 0 elems 0 0
    let oldMask := buildBoolMask 0 fs.oldFlags 0
    let supMask := buildPairListMask fs.supEdges 0
    let flatMask := buildPairListMask fs.flatEdges 0
    let geS8Mask := buildPairListMask fs.geS8Pairs 0
    (nF < 32 ∧ ∀ f ∈ fs.faces, 0 < f.length ∧ ∀ x ∈ f, x < 32) →
    (nE ≤ 31 ∧ nEd ≤ 63 ∧ nD ≤ 127 ∧ nVars ≤ 512) →
    (allDarts = g.darts) →
    (∀ d ∈ allDarts, d.1 < 32 ∧ d.2 < 32) →
    (RawDartIndexSpec g 0 0 fs.faces) →
    (∀ (fi : ℕ), bitTest oldMask fi = fs.oldFlags.getD fi false) →
    (
      ∀ (d : ℕ × ℕ),
        d.1 < 32 →
          d.2 < 32 →
            (if (!(!supMask.beq 0 || !flatMask.beq 0)) = true then 0
              else
                if bitTest supMask (pairKey d.1 d.2) = true then 2
                else if bitTest flatMask (pairKey d.1 d.2) = true then 1 else 0) =
              edgeClass fs d) →
    (
      ∀ {u v : ℕ},
        u < 32 →
          v < 32 →
            (if (!geS8Mask.beq 0) = true then bitTest geS8Mask (pairKey u v)
              else false) =
              inPairs fs.geS8Pairs (u, v)) →
    (
      ∀ {v : ℕ},
        v ∈ elems →
          let ni := (nmRes.1.shiftRight (v.shiftLeft 3)).land 255;
          ni < nVars ∧ denseVal st dgc0 ni = st.ctx.P (LpVarX.inl (LpVar.yn v))) →
    (
      ∀ {d : ℕ × ℕ},
        d ∈ g.darts →
          let ei :=
            ((edgeIdxNat.shiftRight ((pairKey d.1 d.2).shiftLeft 3)).land 255).sub
              1;
          ei < nEd ∧
            baseYe.add ei < nVars ∧
              (let e := edges.getD ei (0, 0);
                e.1 = d.1 ∧ e.2 = d.2 ∨ e.1 = d.2 ∧ e.2 = d.1) ∧
                denseVal st dgc0 (baseYe.add ei) =
                  dist (st.ctx.h d.1) (st.ctx.h d.2)) →
    (
      ∀ {di : ℕ},
        di < nD →
          baseAz.add di < nVars ∧
            denseVal st dgc0 (baseAz.add di) =
              st.ctx.P (LpVarX.inl (LpVar.azim (dr g di)))) →
    (
      ∀ {di : ℕ},
        di < nD →
          baseRh.add di < nVars ∧
            denseVal st dgc0 (baseRh.add di) =
              st.ctx.P (LpVarX.inl (LpVar.rhazim (dr g di)))) →
    (g.darts = listOfDarts st.ctx.L) →
    (∀ (m : ℕ) (hm : m < rawDarts.length), dr g m = rawDarts[m].d) →
    (∀ {d : ℕ × ℕ}, d ∈ g.darts → d.1 ∈ elems ∧ d.2 ∈ elems) →
    CacheDartInfoValid st fs dgc0 := by
  intro g rawDarts elems edRes edges nEd edgeIdxNat nE nF nD baseLn baseRho baseYe baseSol baseTau
    baseAz baseRh nVars dgc0 allDarts nmRes oldMask supMask flatMask geS8Mask hfb_parts hsz_ok
    hallDarts_eq hd_lt32 hraw_spec holdMask_eq heCls_eq hgeS8_fast hdv_yn hdv_ye hdv_az hdv_rh
    hdarts_eq_L hdr_eq hv_mem_elems i hi
  have hbLn : baseLn = nE := rfl
  have hbRho : baseRho = baseLn + nE := rfl
  have hbYe : baseYe = baseRho + nE := rfl
  have hbSol : baseSol = baseYe + nEd := rfl
  have hbTau : baseTau = baseSol + nF := rfl
  have hbAz : baseAz = baseTau + nF := rfl
  have hbRh : baseRh = baseAz + nD := rfl
  have hnVars : nVars = baseRh + nD := rfl
  rw [L8.ofList_getD3 _ _ (by simp; omega) (by simp; omega)]
  simp only [List.getElem_map]
  have hr := hraw_spec.2 i hi
  have hdi_d : rawDarts[i].d = dr g i := (hdr_eq i hi).symm
  have hfIndex : i < (fs.faces.map Core.listPairs).flatten.length := by
    rw [← buildRawDartsAll_length 0 0]
    exact hi
  have hd_flat : (fs.faces.map Core.listPairs).flatten[i] = dr g i :=
    hr.1.symm.trans hdi_d
  rw [hd_flat] at hr
  have hd_mem : dr g i ∈ g.darts := by
    rw [← hallDarts_eq, ← hdi_d]; exact List.mem_map.mpr ⟨rawDarts[i], List.getElem_mem hi,
      rfl⟩
  have hd_L : dr g i ∈ listOfDarts st.ctx.L := hdarts_eq_L ▸ hd_mem
  have hnp := dart_next_prev_mem' st hd_L
  have hprv_mem : g.prevDart (dr g i) ∈ g.darts := hdarts_eq_L.symm ▸ hnp.2
  have hal := dart_alias_eqs st hd_L
  have hv12 := hv_mem_elems hd_mem
  have hv3 := (hv_mem_elems hprv_mem).1
  have hdi_lt32 := hd_lt32 (dr g i) (hallDarts_eq ▸ hd_mem)
  have hprv_lt32 := hd_lt32 (g.prevDart (dr g i)) (hallDarts_eq ▸ hprv_mem)
  have hprv_eq : rawDarts[i].prevD = g.prevDart (dr g i) := hr.2.2.2.2.2.2.1
  have hfi_eq : rawDarts[i].fi = g.faceOf (dr g i) := hr.2.2.1
  refine ⟨hdi_d, hfi_eq, holdMask_eq _, by rw [hdi_d], by rw [hdi_d]; exact hdi_lt32.1,
    by rw [hdi_d]; exact (hdv_yn hv12.1).1, by rw [hdi_d]; exact (hdv_yn hv12.2).1,
    by rw [hprv_eq]; exact (hdv_yn hv3).1,
    by rw [hprv_eq]; exact (hdv_ye hprv_mem).2.1, by rw [hdi_d]; exact (hdv_ye hd_mem).2.1,
    by rw [hr.2.1, Nat.zero_add]; exact (hdv_az hi).1,
    by rw [hr.2.1, Nat.zero_add]; exact (hdv_rh hi).1,
    by rw [hdi_d, (hdv_yn hv12.1).2, hal.1],
    by rw [hdi_d, (hdv_yn hv12.2).2, hal.2.1],
    by rw [hprv_eq, (hdv_yn hv3).2, hal.2.2.1],
    by rw [hprv_eq, (hdv_ye hprv_mem).2.2.2, hal.2.2.2.2.1],
    by rw [hdi_d, (hdv_ye hd_mem).2.2.2, hal.2.2.2.2.2.1],
    by rw [hr.2.1, Nat.zero_add, (hdv_az hi).2],
    by rw [hr.2.1, Nat.zero_add, (hdv_rh hi).2],
    by rw [hprv_eq]; exact heCls_eq _ hprv_lt32.1 hprv_lt32.2,
    by rw [hdi_d]; exact heCls_eq _ hdi_lt32.1 hdi_lt32.2,
    by rw [hdi_d, hprv_eq]; exact hgeS8_fast hdi_lt32.2 hprv_lt32.1,
    hr.2.2.2.2.1⟩

private theorem cacheTriangleDartSpec {fs : DenseFaceState} {st : LpGeoState} :
    let g := st.ctx.gdata
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    let elems := elementsOfFacesFast fs.faces
    let edRes := dedupEdgesAndIdx rawDarts 0 0 0
    let edges := edRes.1
    let nEd := edRes.2.1
    let edgeIdxNat := edRes.2.2
    let nE := elems.length
    let nF := fs.faces.length
    let nD := rawDarts.length
    let baseLn := nE
    let baseRho := Nat.add baseLn nE
    let baseYe := Nat.add baseRho nE
    let baseSol := Nat.add baseYe nEd
    let baseTau := Nat.add baseSol nF
    let baseAz := Nat.add baseTau nF
    let baseRh := Nat.add baseAz nD
    let nVars := Nat.add baseRh nD
    let dgc0 := assembleDenseCache fs rawDarts elems edRes
    let allDarts := rawDarts.map (fun rd => rd.d)
    let nmRes := buildNodeIdxAndMask 0 elems 0 0
    let oldMask := buildBoolMask 0 fs.oldFlags 0
    let supMask := buildPairListMask fs.supEdges 0
    let flatMask := buildPairListMask fs.flatEdges 0
    (nF < 32 ∧ ∀ f ∈ fs.faces, 0 < f.length ∧ ∀ x ∈ f, x < 32) →
    (nE ≤ 31 ∧ nEd ≤ 63 ∧ nD ≤ 127 ∧ nVars ≤ 512) →
    (allDarts = g.darts) →
    (∀ d ∈ allDarts, d.1 < 32 ∧ d.2 < 32) →
    (g.darts.Nodup) →
    (
      ∀ {d : ℕ × ℕ},
        d ∈ g.darts →
          ∃ k,
            ∃ (hk : k < rawDarts.length),
              let rd := rawDarts[k];
              let w := getRawPairWord (buildRawPairNat rawDarts 0) d.1 d.2;
              w = packRawDart rd ∧
                w.land 1 = 1 ∧
                  (w.shiftRight 1).land 127 = rd.di ∧
                    (w.shiftRight 8).land 31 = rd.fi ∧
                      (w.shiftRight 13).land 127 = rd.flen ∧
                        (w.shiftRight 20).land 31 = rd.nextD.2 ∧
                          (w.shiftRight 25).land 31 = rd.prevD.1 ∧
                            rd.d = d ∧
                              rd.di = k ∧
                                rd.fi = g.faceOf d ∧
                                  rd.fi < nF ∧
                                    rd.flen = (g.faces.getD rd.fi []).length ∧
                                      rd.nextD = g.nextDart d ∧
                                        rd.prevD = g.prevDart d ∧
                                          rd.nextD.1 = d.2 ∧ rd.prevD.2 = d.1) →
    (∀ (fi : ℕ), bitTest oldMask fi = fs.oldFlags.getD fi false) →
    (
      ∀ (d : ℕ × ℕ),
        d.1 < 32 →
          d.2 < 32 →
            (if (!(!supMask.beq 0 || !flatMask.beq 0)) = true then 0
              else
                if bitTest supMask (pairKey d.1 d.2) = true then 2
                else if bitTest flatMask (pairKey d.1 d.2) = true then 1 else 0) =
              edgeClass fs d) →
    (
      ∀ (d : ℕ × ℕ),
        (if (!fs.quad23s.isEmpty) = true then isQuad23Diag fs d else false) =
          isQuad23Diag fs d) →
    (
      ∀ (d nxt : ℕ × ℕ),
        (if (!fs.quad23s.isEmpty) = true then isQuad23Apex fs d nxt else false) =
          isQuad23Apex fs d nxt) →
    (
      ∀ {v : ℕ},
        v ∈ elems →
          let ni := (nmRes.1.shiftRight (v.shiftLeft 3)).land 255;
          ni < nVars ∧ denseVal st dgc0 ni = st.ctx.P (LpVarX.inl (LpVar.yn v))) →
    (
      ∀ {d : ℕ × ℕ},
        d ∈ g.darts →
          let ei :=
            ((edgeIdxNat.shiftRight ((pairKey d.1 d.2).shiftLeft 3)).land 255).sub
              1;
          ei < nEd ∧
            baseYe.add ei < nVars ∧
              (let e := edges.getD ei (0, 0);
                e.1 = d.1 ∧ e.2 = d.2 ∨ e.1 = d.2 ∧ e.2 = d.1) ∧
                denseVal st dgc0 (baseYe.add ei) =
                  dist (st.ctx.h d.1) (st.ctx.h d.2)) →
    (
      ∀ {fi : ℕ},
        fi < nF →
          baseSol.add fi < nVars ∧
            denseVal st dgc0 (baseSol.add fi) =
              st.ctx.P (LpVarX.inl (LpVar.sol fi))) →
    (
      ∀ {fi : ℕ},
        fi < nF →
          baseTau.add fi < nVars ∧
            denseVal st dgc0 (baseTau.add fi) =
              st.ctx.P (LpVarX.inl (LpVar.tau fi))) →
    (
      ∀ {di : ℕ},
        di < nD →
          baseAz.add di < nVars ∧
            denseVal st dgc0 (baseAz.add di) =
              st.ctx.P (LpVarX.inl (LpVar.azim (dr g di)))) →
    (
      ∀ {di : ℕ},
        di < nD →
          baseRh.add di < nVars ∧
            denseVal st dgc0 (baseRh.add di) =
              st.ctx.P (LpVarX.inl (LpVar.rhazim (dr g di)))) →
    (g.darts = listOfDarts st.ctx.L) →
    (∀ (m : ℕ) (hm : m < rawDarts.length), dr g m = rawDarts[m].d) →
    (∀ {d : ℕ × ℕ}, d ∈ g.darts → d.1 ∈ elems ∧ d.2 ∈ elems) →
    (
      ∀ (k i : ℕ)
        (hi : i < (List.filter (fun rd => rd.flen.beq k) rawDarts).length),
        let rd := (List.filter (fun rd => rd.flen.beq k) rawDarts)[i];
        rd.d = dk g k i ∧
          rd.d ∈ g.darts ∧
            rd.fi = g.faceOf rd.d ∧
              rd.fi < nF ∧
                rd.nextD = g.nextDart rd.d ∧
                  rd.prevD = g.prevDart rd.d ∧
                    rd.di < nD ∧
                      dr g rd.di = rd.d ∧
                        rd.nextDi < nD ∧
                          dr g rd.nextDi = rd.nextD ∧
                            rd.prevDi < nD ∧ dr g rd.prevDi = rd.prevD) →
    CacheTriangleDartValid st fs dgc0 := by
  intro g rawDarts elems edRes edges nEd edgeIdxNat nE nF nD baseLn baseRho baseYe baseSol baseTau
    baseAz baseRh nVars dgc0 allDarts nmRes oldMask supMask flatMask hfb_parts hsz_ok hallDarts_eq
    hd_lt32 hnd_darts hraw_lookup holdMask_eq heCls_eq hq23_diag_fast hq23_apex_fast hdv_yn hdv_ye
    hdv_sol hdv_tau hdv_az hdv_rh hdarts_eq_L hdr_eq hv_mem_elems hdk_get i hi
  have hbLn : baseLn = nE := rfl
  have hbRho : baseRho = baseLn + nE := rfl
  have hbYe : baseYe = baseRho + nE := rfl
  have hbSol : baseSol = baseYe + nEd := rfl
  have hbTau : baseTau = baseSol + nF := rfl
  have hbAz : baseAz = baseTau + nF := rfl
  have hbRh : baseRh = baseAz + nD := rfl
  have hnVars : nVars = baseRh + nD := rfl
  have hi' : i < (rawDarts.filter (fun rd => Nat.beq rd.flen 3)).length := by simpa
    [dgc0, assembleDenseCache, List.length_map] using hi
  rw [L8.ofList_getD3 _ _ (by simp [List.length_map]; have := List.length_filter_le (fun rd :
    RawDart => Nat.beq rd.flen 3) rawDarts; omega) hi]
  simp only [List.getElem_map]
  set rd := (rawDarts.filter (fun rd => Nat.beq rd.flen 3))[i]
  obtain ⟨hd_eq, hd_mem, hfi_eq, hfi_lt, hnxt_eq, hprv_eq, hdi_lt, hdr_di, hndi_lt, hndr,
    hpdi_lt, hpdr⟩ := hdk_get 3 i hi'
  have hd_L : dk g 3 i ∈ listOfDarts st.ctx.L := hdarts_eq_L ▸ (hd_eq ▸ hd_mem)
  have hnp := dart_next_prev_mem' st hd_L
  have hnxt_mem : g.nextDart (dk g 3 i) ∈ g.darts := hdarts_eq_L.symm ▸ hnp.1
  have hprv_mem : g.prevDart (dk g 3 i) ∈ g.darts := hdarts_eq_L.symm ▸ hnp.2
  have hopp_L : oppDart (dk g 3 i) ∈ listOfDarts st.ctx.L := dart_opp_mem' st hd_L
  have hopp_mem : oppDart (dk g 3 i) ∈ g.darts := hdarts_eq_L.symm ▸ hopp_L
  have hoppNxt_L : g.nextDart (oppDart (dk g 3 i)) ∈ listOfDarts st.ctx.L :=
    (dart_next_prev_mem' st hopp_L).1
  have hoppNxt_mem : g.nextDart (oppDart (dk g 3 i)) ∈ g.darts := hdarts_eq_L.symm ▸ hoppNxt_L
  have hopp2_L : oppDart (g.nextDart (dk g 3 i)) ∈ listOfDarts st.ctx.L := dart_opp_mem' st
    hnp.1
  have hopp2_mem : oppDart (g.nextDart (dk g 3 i)) ∈ g.darts := hdarts_eq_L.symm ▸ hopp2_L
  have hyapex_L : g.prevDart (oppDart (g.nextDart (dk g 3 i))) ∈ listOfDarts st.ctx.L :=
    (dart_next_prev_mem' st hopp2_L).2
  have hyapex_mem : g.prevDart (oppDart (g.nextDart (dk g 3 i))) ∈ g.darts := hdarts_eq_L.symm
    ▸ hyapex_L
  have hyapexP_mem : g.prevDart (g.prevDart (oppDart (g.nextDart (dk g 3 i)))) ∈ g.darts :=
    hdarts_eq_L.symm ▸ (dart_next_prev_mem' st hyapex_L).2
  -- RawPairNat lookups for opp, oppNext, oppNxt, yapex
  obtain ⟨_, _, _, _, _, _, _, h1_n2, _, _, _, _, _, _, h1_nxt, _, h1_n1, _⟩ := hraw_lookup
    hopp_mem
  have hoppNextV1_eq : (dk g 3 i).1 = (g.nextDart (oppDart (dk g 3 i))).1 := by
    simpa [oppDart, h1_nxt] using h1_n1.symm
  have hoppNextV2_eq : Nat.land (Nat.shiftRight (getRawPairWord (buildRawPairNat rawDarts 0)
    (dk g 3 i).2 (dk g 3 i).1) 20) 31 =
      (g.nextDart (oppDart (dk g 3 i))).2 := by
    simpa [oppDart, h1_nxt] using h1_n2
  obtain ⟨k_on, hk_on, _, _, hon_di, _, _, _, _, hon_d, hon_di_eq, _, _, _, _, _, _, _⟩ :=
    hraw_lookup hoppNxt_mem
  have hon_di_val : Nat.land (Nat.shiftRight (getRawPairWord (buildRawPairNat rawDarts 0)
    (g.nextDart (oppDart (dk g 3 i))).1 (g.nextDart (oppDart (dk g 3 i))).2) 1) 127 = k_on :=
    by
    rw [hon_di, hon_di_eq]
  obtain ⟨_, _, _, _, _, _, _, _, h2_p1, _, _, _, _, _, _, h2_prv, _, h2_p2⟩ := hraw_lookup
    hopp2_mem
  have hyapexV1_eq : Nat.land (Nat.shiftRight (getRawPairWord (buildRawPairNat rawDarts 0)
    (g.nextDart (dk g 3 i)).2 (g.nextDart (dk g 3 i)).1) 25) 31 =
      (g.prevDart (oppDart (g.nextDart (dk g 3 i)))).1 := by
    simpa [oppDart, h2_prv] using h2_p1
  have hyapexV2_eq : (g.nextDart (dk g 3 i)).2 = (g.prevDart (oppDart (g.nextDart (dk g 3
    i)))).2 := by
    simpa [oppDart, h2_prv] using h2_p2.symm
  obtain ⟨_, _, _, _, _, _, _, _, h3_p1, _, _, _, _, _, _, h3_prv, _, h3_p2⟩ := hraw_lookup
    hyapex_mem
  have hyapexP1_eq : Nat.land (Nat.shiftRight (getRawPairWord (buildRawPairNat rawDarts 0)
        (g.prevDart (oppDart (g.nextDart (dk g 3 i)))).1 (g.prevDart (oppDart (g.nextDart (dk
          g 3 i)))).2) 25) 31 =
      (g.prevDart (g.prevDart (oppDart (g.nextDart (dk g 3 i))))).1 := by
    rw [h3_p1, h3_prv]
  have hyapexP2_eq : (g.prevDart (oppDart (g.nextDart (dk g 3 i)))).1 =
      (g.prevDart (g.prevDart (oppDart (g.nextDart (dk g 3 i))))).2 := by
    simpa [h3_prv] using h3_p2.symm
  have hal := dart_alias_eqs st hd_L
  have hal_prv := dart_alias_eqs st hnp.2
  have hal_on := dart_alias_eqs st hoppNxt_L
  have hal_yp := dart_alias_eqs st hyapex_L
  have hnp_inv : g.nextDart (g.prevDart (dk g 3 i)) = dk g 3 i := nextDart_prevDart_eq g
    hnd_darts (hd_eq ▸ hd_mem)
  have hv12 := hv_mem_elems (hd_eq ▸ hd_mem)
  have hv3 := (hv_mem_elems hprv_mem).1
  have hdl32 := hd_lt32 _ (hallDarts_eq ▸ (hd_eq ▸ hd_mem))
  have hnl32 := hd_lt32 _ (hallDarts_eq ▸ hnxt_mem)
  have hpl32 := hd_lt32 _ (hallDarts_eq ▸ hprv_mem)
  rw [hd_eq] at hfi_eq hnxt_eq hprv_eq hdr_di
  rw [hnxt_eq] at hndr
  rw [hprv_eq] at hpdr
  rw [hfi_eq, hnxt_eq, hprv_eq, hd_eq]
  refine ⟨rfl, hfi_eq ▸ hfi_lt, holdMask_eq _, rfl, rfl, rfl, hdl32.1, hdl32.2, hpl32.1,
    (hdv_ye hnxt_mem).1, (hdv_ye hprv_mem).1, (hdv_ye (hd_eq ▸ hd_mem)).1,
    (hdv_ye hnxt_mem).2.2.1, (hdv_ye hprv_mem).2.2.1, (hdv_ye (hd_eq ▸ hd_mem)).2.2.1,
    heCls_eq _ hnl32.1 hnl32.2, heCls_eq _ hpl32.1 hpl32.2, heCls_eq _ hdl32.1 hdl32.2,
    (hdv_yn hv12.1).1, (hdv_yn hv12.2).1, (hdv_yn hv3).1,
    (hdv_ye hnxt_mem).2.1, (hdv_ye hprv_mem).2.1, (hdv_ye (hd_eq ▸ hd_mem)).2.1,
    (hdv_az hdi_lt).1, (hdv_az hndi_lt).1, (hdv_az hpdi_lt).1,
    (hdv_rh hdi_lt).1, (hdv_rh hndi_lt).1, (hdv_rh hpdi_lt).1,
    (hdv_sol (hfi_eq ▸ hfi_lt)).1, (hdv_tau (hfi_eq ▸ hfi_lt)).1,
    by rw [hoppNextV2_eq]; exact (hdv_yn (hv_mem_elems hoppNxt_mem).2).1,
    by rw [hoppNextV2_eq, hoppNextV1_eq]; exact (hdv_ye hoppNxt_mem).2.1,
    by rw [hoppNextV2_eq, hoppNextV1_eq, hon_di_val]; exact (hdv_az hk_on).1,
    by rw [hyapexV1_eq, hyapexV2_eq, hyapexP1_eq, hyapexP2_eq]; exact (hdv_ye
      hyapexP_mem).2.1,
    by rw [hyapexV1_eq, hyapexV2_eq]; exact (hdv_ye hyapex_mem).2.1,
    by rw [(hdv_yn hv12.1).2, hal.1],
    by rw [(hdv_yn hv12.2).2, hal.2.1],
    by rw [(hdv_yn hv3).2, hal.2.2.1],
    by rw [(hdv_ye hnxt_mem).2.2.2, hal.2.2.2.1],
    by rw [(hdv_ye hprv_mem).2.2.2, hal.2.2.2.2.1],
    by rw [(hdv_ye (hd_eq ▸ hd_mem)).2.2.2, hal.2.2.2.2.2.1],
    by rw [(hdv_ye (hd_eq ▸ hd_mem)).2.2.2, hal_prv.2.2.2.1, hnp_inv],
    by rw [(hdv_az hdi_lt).2, hdr_di],
    by rw [(hdv_az hndi_lt).2, hndr, hal.2.2.2.2.2.2.1],
    by rw [(hdv_az hpdi_lt).2, hpdr, hal.2.2.2.2.2.2.2.1],
    by rw [(hdv_rh hdi_lt).2, hdr_di],
    by rw [(hdv_rh hndi_lt).2, hndr, hal.2.2.2.2.2.2.2.2.1],
    by rw [(hdv_rh hpdi_lt).2, hpdr, hal.2.2.2.2.2.2.2.2.2],
    (hdv_sol (hfi_eq ▸ hfi_lt)).2,
    (hdv_tau (hfi_eq ▸ hfi_lt)).2,
    by rw [hoppNextV2_eq, (hdv_yn (hv_mem_elems hoppNxt_mem).2).2, hal_on.2.1],
    by rw [hoppNextV2_eq, hoppNextV1_eq, (hdv_ye hoppNxt_mem).2.2.2, hal_on.2.2.2.2.2.1],
    by rw [hoppNextV2_eq, hoppNextV1_eq, hon_di_val, (hdv_az hk_on).2, hdr_eq k_on hk_on,
      hon_d],
    by rw [hyapexV1_eq, hyapexV2_eq, hyapexP1_eq, hyapexP2_eq, (hdv_ye hyapexP_mem).2.2.2,
      hal_yp.2.2.2.2.1],
    by rw [hyapexV1_eq, hyapexV2_eq, (hdv_ye hyapex_mem).2.2.2, hal_yp.2.2.2.2.2.1],
    hq23_diag_fast _, hq23_apex_fast _ _⟩

private theorem cacheQuadrilateralDartSpec {fs : DenseFaceState} {st : LpGeoState} :
    let g := st.ctx.gdata
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    let elems := elementsOfFacesFast fs.faces
    let edRes := dedupEdgesAndIdx rawDarts 0 0 0
    let edges := edRes.1
    let nEd := edRes.2.1
    let edgeIdxNat := edRes.2.2
    let nE := elems.length
    let nF := fs.faces.length
    let nD := rawDarts.length
    let baseLn := nE
    let baseRho := Nat.add baseLn nE
    let baseYe := Nat.add baseRho nE
    let baseSol := Nat.add baseYe nEd
    let baseTau := Nat.add baseSol nF
    let baseAz := Nat.add baseTau nF
    let baseRh := Nat.add baseAz nD
    let nVars := Nat.add baseRh nD
    let dgc0 := assembleDenseCache fs rawDarts elems edRes
    let allDarts := rawDarts.map (fun rd => rd.d)
    let nmRes := buildNodeIdxAndMask 0 elems 0 0
    let oldMask := buildBoolMask 0 fs.oldFlags 0
    let supMask := buildPairListMask fs.supEdges 0
    let flatMask := buildPairListMask fs.flatEdges 0
    let ge3Mask := buildPairListMask fs.ge3Pairs 0
    let geS8Mask := buildPairListMask fs.geS8Pairs 0
    (g = { faces := fs.faces }) →
    (nF < 32 ∧ ∀ f ∈ fs.faces, 0 < f.length ∧ ∀ x ∈ f, x < 32) →
    (nE ≤ 31 ∧ nEd ≤ 63 ∧ nD ≤ 127 ∧ nVars ≤ 512) →
    (allDarts = g.darts) →
    (∀ d ∈ allDarts, d.1 < 32 ∧ d.2 < 32) →
    (
      ∀ {d : ℕ × ℕ},
        d ∈ g.darts →
          ∃ k,
            ∃ (hk : k < rawDarts.length),
              let rd := rawDarts[k];
              let w := getRawPairWord (buildRawPairNat rawDarts 0) d.1 d.2;
              w = packRawDart rd ∧
                w.land 1 = 1 ∧
                  (w.shiftRight 1).land 127 = rd.di ∧
                    (w.shiftRight 8).land 31 = rd.fi ∧
                      (w.shiftRight 13).land 127 = rd.flen ∧
                        (w.shiftRight 20).land 31 = rd.nextD.2 ∧
                          (w.shiftRight 25).land 31 = rd.prevD.1 ∧
                            rd.d = d ∧
                              rd.di = k ∧
                                rd.fi = g.faceOf d ∧
                                  rd.fi < nF ∧
                                    rd.flen = (g.faces.getD rd.fi []).length ∧
                                      rd.nextD = g.nextDart d ∧
                                        rd.prevD = g.prevDart d ∧
                                          rd.nextD.1 = d.2 ∧ rd.prevD.2 = d.1) →
    (∀ (fi : ℕ), bitTest oldMask fi = fs.oldFlags.getD fi false) →
    (
      ∀ (d : ℕ × ℕ),
        d.1 < 32 →
          d.2 < 32 →
            (if (!(!supMask.beq 0 || !flatMask.beq 0)) = true then 0
              else
                if bitTest supMask (pairKey d.1 d.2) = true then 2
                else if bitTest flatMask (pairKey d.1 d.2) = true then 1 else 0) =
              edgeClass fs d) →
    (
      ∀ {u v : ℕ},
        u < 32 →
          v < 32 →
            (if (!geS8Mask.beq 0) = true then bitTest geS8Mask (pairKey u v)
              else false) =
              inPairs fs.geS8Pairs (u, v)) →
    (
      ∀ {u v : ℕ},
        u < 32 →
          v < 32 →
            (if (!ge3Mask.beq 0) = true then bitTest ge3Mask (pairKey u v)
              else false) =
              inPairs fs.ge3Pairs (u, v)) →
    (
      ∀ {v : ℕ},
        v ∈ elems →
          let ni := (nmRes.1.shiftRight (v.shiftLeft 3)).land 255;
          ni < nVars ∧ denseVal st dgc0 ni = st.ctx.P (LpVarX.inl (LpVar.yn v))) →
    (
      ∀ {d : ℕ × ℕ},
        d ∈ g.darts →
          let ei :=
            ((edgeIdxNat.shiftRight ((pairKey d.1 d.2).shiftLeft 3)).land 255).sub
              1;
          ei < nEd ∧
            baseYe.add ei < nVars ∧
              (let e := edges.getD ei (0, 0);
                e.1 = d.1 ∧ e.2 = d.2 ∨ e.1 = d.2 ∧ e.2 = d.1) ∧
                denseVal st dgc0 (baseYe.add ei) =
                  dist (st.ctx.h d.1) (st.ctx.h d.2)) →
    (
      ∀ {fi : ℕ},
        fi < nF →
          baseTau.add fi < nVars ∧
            denseVal st dgc0 (baseTau.add fi) =
              st.ctx.P (LpVarX.inl (LpVar.tau fi))) →
    (
      ∀ {di : ℕ},
        di < nD →
          baseAz.add di < nVars ∧
            denseVal st dgc0 (baseAz.add di) =
              st.ctx.P (LpVarX.inl (LpVar.azim (dr g di)))) →
    (g.darts = listOfDarts st.ctx.L) →
    (∀ {d : ℕ × ℕ}, d ∈ g.darts → d.1 ∈ elems ∧ d.2 ∈ elems) →
    (
      ∀ (k i : ℕ)
        (hi : i < (List.filter (fun rd => rd.flen.beq k) rawDarts).length),
        let rd := (List.filter (fun rd => rd.flen.beq k) rawDarts)[i];
        rd.d = dk g k i ∧
          rd.d ∈ g.darts ∧
            rd.fi = g.faceOf rd.d ∧
              rd.fi < nF ∧
                rd.nextD = g.nextDart rd.d ∧
                  rd.prevD = g.prevDart rd.d ∧
                    rd.di < nD ∧
                      dr g rd.di = rd.d ∧
                        rd.nextDi < nD ∧
                          dr g rd.nextDi = rd.nextD ∧
                            rd.prevDi < nD ∧ dr g rd.prevDi = rd.prevD) →
    CacheQuadrilateralDartValid st fs dgc0 := by
  intro g rawDarts elems edRes edges nEd edgeIdxNat nE nF nD baseLn baseRho baseYe baseSol baseTau
    baseAz baseRh nVars dgc0 allDarts nmRes oldMask supMask flatMask ge3Mask geS8Mask hgdata
    hfb_parts hsz_ok hallDarts_eq hd_lt32 hraw_lookup holdMask_eq heCls_eq hgeS8_fast hge3_fast
    hdv_yn hdv_ye hdv_tau hdv_az hdarts_eq_L hv_mem_elems hdk_get i hi
  have hbLn : baseLn = nE := rfl
  have hbRho : baseRho = baseLn + nE := rfl
  have hbYe : baseYe = baseRho + nE := rfl
  have hbSol : baseSol = baseYe + nEd := rfl
  have hbTau : baseTau = baseSol + nF := rfl
  have hbAz : baseAz = baseTau + nF := rfl
  have hbRh : baseRh = baseAz + nD := rfl
  have hnVars : nVars = baseRh + nD := rfl
  have hi' : i < (rawDarts.filter (fun rd => Nat.beq rd.flen 4)).length := by simpa
    [dgc0, assembleDenseCache, List.length_map] using hi
  rw [L8.ofList_getD3 _ _ (by simp [List.length_map]; have := List.length_filter_le (fun rd :
    RawDart => Nat.beq rd.flen 4) rawDarts; omega) hi]
  simp only [List.getElem_map]
  set rd := (rawDarts.filter (fun rd => Nat.beq rd.flen 4))[i]
  obtain ⟨hd_eq, hd_mem, hfi_eq, hfi_lt, hnxt_eq, hprv_eq, hdi_lt, hdr_di, _, _, _, _⟩ :=
    hdk_get 4 i hi'
  have hd_L : dk g 4 i ∈ listOfDarts st.ctx.L := hdarts_eq_L ▸ (hd_eq ▸ hd_mem)
  have hnp := dart_next_prev_mem' st hd_L
  have hnxt_mem : g.nextDart (dk g 4 i) ∈ g.darts := hdarts_eq_L.symm ▸ hnp.1
  have hprv_mem : g.prevDart (dk g 4 i) ∈ g.darts := hdarts_eq_L.symm ▸ hnp.2
  have hpp_mem : g.prevDart (g.prevDart (dk g 4 i)) ∈ g.darts := hdarts_eq_L.symm ▸
    (dart_next_prev_mem' st hnp.2).2
  have hpn_mem : g.prevDart (g.nextDart (dk g 4 i)) ∈ g.darts := hdarts_eq_L.symm ▸
    (dart_next_prev_mem' st hnp.1).2
  obtain ⟨_, _, _, _, _, _, _, _, hp_p1, _, _, _, _, _, _, hp_prv, _, hp_p2⟩ := hraw_lookup
    hprv_mem
  obtain ⟨_, _, _, _, _, _, _, _, hn_p1, _, _, _, _, _, _, hn_prv, _, hn_p2⟩ := hraw_lookup
    hnxt_mem
  have hpp1_eq : Nat.land (Nat.shiftRight (getRawPairWord (buildRawPairNat rawDarts 0)
    (g.prevDart (dk g 4 i)).1 (g.prevDart (dk g 4 i)).2) 25) 31 =
      (g.prevDart (g.prevDart (dk g 4 i))).1 := by rw [hp_p1, hp_prv]
  have hpp2_eq : (g.prevDart (dk g 4 i)).1 = (g.prevDart (g.prevDart (dk g 4 i))).2 := by
    simpa [hp_prv] using hp_p2.symm
  have hpn1_eq : Nat.land (Nat.shiftRight (getRawPairWord (buildRawPairNat rawDarts 0)
    (g.nextDart (dk g 4 i)).1 (g.nextDart (dk g 4 i)).2) 25) 31 =
      (g.prevDart (g.nextDart (dk g 4 i))).1 := by rw [hn_p1, hn_prv]
  have hpn2_eq : (g.nextDart (dk g 4 i)).1 = (g.prevDart (g.nextDart (dk g 4 i))).2 := by
    simpa [hn_prv] using hn_p2.symm
  have hal := dart_alias_eqs st hd_L
  have hal_prv := dart_alias_eqs st hnp.2
  have hal_nxt := dart_alias_eqs st hnp.1
  have hv12 := hv_mem_elems (hd_eq ▸ hd_mem)
  have hv3 := (hv_mem_elems hprv_mem).1
  have hdl32 := hd_lt32 _ (hallDarts_eq ▸ (hd_eq ▸ hd_mem))
  have hpl32 := hd_lt32 _ (hallDarts_eq ▸ hprv_mem)
  have hf_eq : (L8.ofList 2 fs.faces).getD 2 rd.fi [] = g.faces.getD rd.fi [] := by
    have hfi_lt' : rd.fi < fs.faces.length := hfi_lt
    rw [L8.ofList_getD2 fs.faces [] (by omega) hfi_lt', hgdata]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi_lt', Option.getD_some]
  rw [hd_eq] at hfi_eq hnxt_eq hprv_eq hdr_di
  rw [hf_eq, hfi_eq, hnxt_eq, hprv_eq, hd_eq]
  refine ⟨rfl, hfi_eq ▸ hfi_lt, holdMask_eq _,
    (hdv_yn hv12.1).1, (hdv_yn hv12.2).1, (hdv_yn hv3).1,
    (hdv_ye hprv_mem).2.1, (hdv_ye (hd_eq ▸ hd_mem)).2.1,
    by rw [hpp1_eq, hpp2_eq]; exact (hdv_ye hpp_mem).2.1, (hdv_ye hprv_mem).2.1,
    by rw [hpn1_eq, hpn2_eq]; exact (hdv_ye hpn_mem).2.1, (hdv_ye hnxt_mem).2.1,
    (hdv_az hdi_lt).1, (hdv_tau (hfi_eq ▸ hfi_lt)).1,
    by rw [(hdv_yn hv12.1).2, hal.1],
    by rw [(hdv_yn hv12.2).2, hal.2.1],
    by rw [(hdv_yn hv3).2, hal.2.2.1],
    by rw [(hdv_ye hprv_mem).2.2.2, hal.2.2.2.2.1],
    by rw [(hdv_ye (hd_eq ▸ hd_mem)).2.2.2, hal.2.2.2.2.2.1],
    by rw [hpp1_eq, hpp2_eq, (hdv_ye hpp_mem).2.2.2, hal_prv.2.2.2.2.1],
    by rw [(hdv_ye hprv_mem).2.2.2, hal_prv.2.2.2.2.2.1],
    by rw [hpn1_eq, hpn2_eq, (hdv_ye hpn_mem).2.2.2, hal_nxt.2.2.2.2.1],
    by rw [(hdv_ye hnxt_mem).2.2.2, hal_nxt.2.2.2.2.2.1],
    by rw [(hdv_az hdi_lt).2, hdr_di],
    (hdv_tau (hfi_eq ▸ hfi_lt)).2,
    heCls_eq _ hpl32.1 hpl32.2, heCls_eq _ hdl32.1 hdl32.2,
    hge3_fast hdl32.2 hpl32.1, hgeS8_fast hdl32.2 hpl32.1, rfl, rfl⟩

private theorem cachePentagonDartSpec {fs : DenseFaceState} {st : LpGeoState} :
    let g := st.ctx.gdata
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    let elems := elementsOfFacesFast fs.faces
    let edRes := dedupEdgesAndIdx rawDarts 0 0 0
    let nEd := edRes.2.1
    let nE := elems.length
    let nF := fs.faces.length
    let nD := rawDarts.length
    let baseLn := nE
    let baseRho := Nat.add baseLn nE
    let baseYe := Nat.add baseRho nE
    let baseSol := Nat.add baseYe nEd
    let baseTau := Nat.add baseSol nF
    let baseAz := Nat.add baseTau nF
    let baseRh := Nat.add baseAz nD
    let nVars := Nat.add baseRh nD
    let dgc0 := assembleDenseCache fs rawDarts elems edRes
    let oldMask := buildBoolMask 0 fs.oldFlags 0
    (g = { faces := fs.faces }) →
    (nF < 32 ∧ ∀ f ∈ fs.faces, 0 < f.length ∧ ∀ x ∈ f, x < 32) →
    (nE ≤ 31 ∧ nEd ≤ 63 ∧ nD ≤ 127 ∧ nVars ≤ 512) →
    (∀ (fi : ℕ), bitTest oldMask fi = fs.oldFlags.getD fi false) →
    (
      ∀ {fi : ℕ},
        fi < nF →
          baseTau.add fi < nVars ∧
            denseVal st dgc0 (baseTau.add fi) =
              st.ctx.P (LpVarX.inl (LpVar.tau fi))) →
    (
      ∀ (k i : ℕ)
        (hi : i < (List.filter (fun rd => rd.flen.beq k) rawDarts).length),
        let rd := (List.filter (fun rd => rd.flen.beq k) rawDarts)[i];
        rd.d = dk g k i ∧
          rd.d ∈ g.darts ∧
            rd.fi = g.faceOf rd.d ∧
              rd.fi < nF ∧
                rd.nextD = g.nextDart rd.d ∧
                  rd.prevD = g.prevDart rd.d ∧
                    rd.di < nD ∧
                      dr g rd.di = rd.d ∧
                        rd.nextDi < nD ∧
                          dr g rd.nextDi = rd.nextD ∧
                            rd.prevDi < nD ∧ dr g rd.prevDi = rd.prevD) →
    CachePentagonDartValid st fs dgc0 := by
  intro g rawDarts elems edRes nEd nE nF nD baseLn baseRho baseYe baseSol baseTau baseAz baseRh
    nVars dgc0 oldMask hgdata hfb_parts hsz_ok holdMask_eq hdv_tau hdk_get i hi
  have hbLn : baseLn = nE := rfl
  have hbRho : baseRho = baseLn + nE := rfl
  have hbYe : baseYe = baseRho + nE := rfl
  have hbSol : baseSol = baseYe + nEd := rfl
  have hbTau : baseTau = baseSol + nF := rfl
  have hbAz : baseAz = baseTau + nF := rfl
  have hbRh : baseRh = baseAz + nD := rfl
  have hnVars : nVars = baseRh + nD := rfl
  have hi' : i < (rawDarts.filter (fun rd => Nat.beq rd.flen 5)).length := by simpa
    [dgc0, assembleDenseCache, List.length_map] using hi
  rw [L8.ofList_getD3 _ _ (by simp [List.length_map]; have := List.length_filter_le (fun rd :
    RawDart => Nat.beq rd.flen 5) rawDarts; omega) hi]
  simp only [List.getElem_map]
  set rd := (rawDarts.filter (fun rd => Nat.beq rd.flen 5))[i]
  obtain ⟨hd_eq, _, hfi_eq, hfi_lt, _⟩ := hdk_get 5 i hi'
  have hf_eq : (L8.ofList 2 fs.faces).getD 2 rd.fi [] = g.faces.getD rd.fi [] := by
    have hfi_lt' : rd.fi < fs.faces.length := hfi_lt
    rw [L8.ofList_getD2 fs.faces [] (by omega) hfi_lt', hgdata]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi_lt', Option.getD_some]
  rw [hd_eq] at hfi_eq; rw [hf_eq, hfi_eq]
  exact ⟨rfl, hfi_eq ▸ hfi_lt, holdMask_eq _, (hdv_tau (hfi_eq ▸ hfi_lt)).1, (hdv_tau (hfi_eq
    ▸ hfi_lt)).2, rfl⟩

private theorem cacheHexagonDartSpec {fs : DenseFaceState} {st : LpGeoState} :
    let g := st.ctx.gdata
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    let elems := elementsOfFacesFast fs.faces
    let edRes := dedupEdgesAndIdx rawDarts 0 0 0
    let nEd := edRes.2.1
    let nE := elems.length
    let nF := fs.faces.length
    let nD := rawDarts.length
    let baseLn := nE
    let baseRho := Nat.add baseLn nE
    let baseYe := Nat.add baseRho nE
    let baseSol := Nat.add baseYe nEd
    let baseTau := Nat.add baseSol nF
    let baseAz := Nat.add baseTau nF
    let baseRh := Nat.add baseAz nD
    let nVars := Nat.add baseRh nD
    let dgc0 := assembleDenseCache fs rawDarts elems edRes
    let oldMask := buildBoolMask 0 fs.oldFlags 0
    (nF < 32 ∧ ∀ f ∈ fs.faces, 0 < f.length ∧ ∀ x ∈ f, x < 32) →
    (nE ≤ 31 ∧ nEd ≤ 63 ∧ nD ≤ 127 ∧ nVars ≤ 512) →
    (∀ (fi : ℕ), bitTest oldMask fi = fs.oldFlags.getD fi false) →
    (
      ∀ {fi : ℕ},
        fi < nF →
          baseTau.add fi < nVars ∧
            denseVal st dgc0 (baseTau.add fi) =
              st.ctx.P (LpVarX.inl (LpVar.tau fi))) →
    (
      ∀ (k i : ℕ)
        (hi : i < (List.filter (fun rd => rd.flen.beq k) rawDarts).length),
        let rd := (List.filter (fun rd => rd.flen.beq k) rawDarts)[i];
        rd.d = dk g k i ∧
          rd.d ∈ g.darts ∧
            rd.fi = g.faceOf rd.d ∧
              rd.fi < nF ∧
                rd.nextD = g.nextDart rd.d ∧
                  rd.prevD = g.prevDart rd.d ∧
                    rd.di < nD ∧
                      dr g rd.di = rd.d ∧
                        rd.nextDi < nD ∧
                          dr g rd.nextDi = rd.nextD ∧
                            rd.prevDi < nD ∧ dr g rd.prevDi = rd.prevD) →
    CacheHexagonDartValid st fs dgc0 := by
  intro g rawDarts elems edRes nEd nE nF nD baseLn baseRho baseYe baseSol baseTau baseAz baseRh
    nVars dgc0 oldMask hfb_parts hsz_ok holdMask_eq hdv_tau hdk_get i hi
  have hbLn : baseLn = nE := rfl
  have hbRho : baseRho = baseLn + nE := rfl
  have hbYe : baseYe = baseRho + nE := rfl
  have hbSol : baseSol = baseYe + nEd := rfl
  have hbTau : baseTau = baseSol + nF := rfl
  have hbAz : baseAz = baseTau + nF := rfl
  have hbRh : baseRh = baseAz + nD := rfl
  have hnVars : nVars = baseRh + nD := rfl
  have hi' : i < (rawDarts.filter (fun rd => Nat.beq rd.flen 6)).length := by simpa
    [dgc0, assembleDenseCache, List.length_map] using hi
  rw [L8.ofList_getD3 _ _ (by simp [List.length_map]; have := List.length_filter_le (fun rd :
    RawDart => Nat.beq rd.flen 6) rawDarts; omega) hi]
  simp only [List.getElem_map]
  set rd := (rawDarts.filter (fun rd => Nat.beq rd.flen 6))[i]
  obtain ⟨hd_eq, _, hfi_eq, hfi_lt, _⟩ := hdk_get 6 i hi'
  rw [hd_eq] at hfi_eq; rw [hfi_eq]
  exact ⟨rfl, hfi_eq ▸ hfi_lt, holdMask_eq _, (hdv_tau (hfi_eq ▸ hfi_lt)).1, (hdv_tau (hfi_eq
    ▸ hfi_lt)).2⟩

private theorem denseCacheBuildGuards {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hgc : buildDenseCache fs = some dgc) :
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    let elems := elementsOfFacesFast fs.faces
    let edRes := dedupEdgesAndIdx rawDarts 0 0 0
    let packed := assembleDenseCache fs rawDarts elems edRes
    facesBoundOk fs.faces = true ∧ checkNodupDartsNat rawDarts 0 = true ∧
      (packed.nE ≤ 31 ∧ packed.nEd ≤ 63 ∧ packed.nD ≤ 127 ∧ packed.nVars ≤ 512) ∧
      packed = dgc := by
  intro rawDarts elems edRes packed
  rw [buildDenseCache_eq_spec] at hgc
  unfold buildDenseCacheSpec at hgc
  by_cases hfb : facesBoundOk fs.faces = false
  · rw [hfb] at hgc
    simp at hgc
  have hfb_t := Bool.eq_true_of_not_eq_false hfb
  rw [hfb_t] at hgc
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgc
  by_cases hnd : checkNodupDartsNat rawDarts 0 = false
  · rw [hnd] at hgc
    simp at hgc
  have hnd_t := Bool.eq_true_of_not_eq_false hnd
  rw [hnd_t] at hgc
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgc
  change (if Nat.blt 31 packed.nE || Nat.blt 63 packed.nEd ||
    Nat.blt 127 packed.nD || Nat.blt 512 packed.nVars then none else some packed) = some dgc at hgc
  split at hgc
  · contradiction
  · rename_i hsz
    simp only [Bool.or_eq_true, Nat.blt_eq, not_or, not_lt] at hsz
    exact ⟨hfb_t, hnd_t, ⟨hsz.1.1.1, hsz.1.1.2, hsz.1.2, hsz.2⟩, Option.some.inj hgc⟩

private theorem guardedQuad23Diag_eq (fs : DenseFaceState) :
    ∀ d, (if !fs.quad23s.isEmpty then isQuad23Diag fs d else false) =
      isQuad23Diag fs d := by
  intro d; cases h : fs.quad23s with
  | nil => simp [isQuad23Diag, h]
  | cons _ _ => simp

private theorem guardedQuad23Apex_eq (fs : DenseFaceState) :
    ∀ d nxt, (if !fs.quad23s.isEmpty then isQuad23Apex fs d nxt else false) =
      isQuad23Apex fs d nxt := by
  intro d nxt; cases h : fs.quad23s with
  | nil => simp [isQuad23Apex, h]
  | cons _ _ => simp

private theorem elementsOfFacesFast_bounds (faces : List (List Nat))
    (hvertices : ∀ f ∈ faces, ∀ v ∈ f, v < 32) :
    (elementsOfFacesFast faces).Nodup ∧ ∀ v ∈ elementsOfFacesFast faces, v < 32 := by
  rw [elementsOfFacesFast_eq]
  refine ⟨(elementsGo_spec faces.flatten).1, ?_⟩
  intro v hv
  have hm : v ∈ faces.flatten := ((elementsGo_spec faces.flatten).2 v).mp hv
  obtain ⟨f, hf, hvf⟩ := List.mem_flatten.mp hm
  exact hvertices f hf v hvf

/-- Master cache validity theorem: `buildDenseCache fs = some dgc` establishes ALL
lookup, alias-equality, and guard-alignment specs in `DenseCacheValid st fs dgc`! -/
theorem buildDenseCache_sound {st0 : LpGeoState} {fs : DenseFaceState} {st : LpGeoState}
    (hpv : PathStateValid st0 (toM25PS fs) st) {dgc : DenseGraphCache}
    (hgc : buildDenseCache fs = some dgc) :
    DenseCacheValid st fs dgc := by
  have hfaces : st.ctx.L = fs.faces := hpv.faces_eq
  have hgdata : st.ctx.gdata = ⟨fs.faces⟩ := by
    change ({ faces := st.ctx.L } : GraphData) = ⟨fs.faces⟩; rw [hfaces]
  set g := st.ctx.gdata
  obtain ⟨hfb, hndb_t, hsz_ok, hdgc⟩ := denseCacheBuildGuards hgc
  have hfb_parts : fs.faces.length < 32 ∧ ∀ f ∈ fs.faces, 0 < f.length ∧ ∀ x ∈ f, x < 32 := by
    unfold facesBoundOk at hfb
    simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at hfb
    exact hfb
  set rawDarts := buildRawDartsAll 0 0 fs.faces
  set elems := elementsOfFacesFast fs.faces
  set edRes := dedupEdgesAndIdx rawDarts 0 0 0
  set edges := edRes.1
  set nEd := edRes.2.1
  set edgeIdxNat := edRes.2.2
  set nE := elems.length
  set nF := fs.faces.length
  set nD := rawDarts.length
  let dgc0 := assembleDenseCache fs rawDarts elems edRes
  change nE ≤ 31 ∧ nEd ≤ 63 ∧ nD ≤ 127 ∧ dgc0.nVars ≤ 512 at hsz_ok
  change dgc0 = dgc at hdgc
  subst dgc
  -- Show `allDarts = g.darts` and `g.darts.Nodup`
  set allDarts := rawDarts.map (fun rd => rd.d)
  have hallDarts_eq : allDarts = g.darts := by
    rw [hgdata]
    exact rawDartsAll_darts 0 0 fs.faces
  have hd_lt32 : ∀ d ∈ allDarts, d.1 < 32 ∧ d.2 < 32 := by
    rw [hallDarts_eq]
    exact graphDartVertexBounds hgdata hfb_parts.2
  have hrd_lt32 : ∀ rd ∈ rawDarts, rd.d.1 < 32 ∧ rd.d.2 < 32 := fun rd hrd =>
    hd_lt32 rd.d (List.mem_map.mpr ⟨rd, hrd, rfl⟩)
  have hnd_darts : g.darts.Nodup := by
    rw [← hallDarts_eq]; exact (checkNodupDartsNat_sound rawDarts 0 hrd_lt32 hndb_t).1
  have hraw_spec := buildRawDartsAll_spec g hnd_darts 0 0 fs.faces
    (fun j hj => ⟨by rw [hgdata]; simpa using hj, by simp [hgdata]⟩)
    (fun j hj => (hfb_parts.2 fs.faces[j] (List.getElem_mem hj)).1)
  have helems_fast : elems = Core.elementsOfFaces fs.faces := elementsOfFacesFast_eq fs.faces
  have helems_eq : elems = g.elements := by
    rw [helems_fast, hgdata]
    exact elementsOfFaces_eq fs.faces
  obtain ⟨helems_nd, helems_lt⟩ :=
    elementsOfFacesFast_bounds fs.faces (fun f hf => (hfb_parts.2 f hf).2)
  have hedges_spec := dedupEdgesAndIdx_spec rawDarts 0 0 0 hrd_lt32 (fun _ _ _ _ _ => getByte_zero
    _)
  have hedges_len : edges.length = nEd := by
    have hlen := hedges_spec.1
    dsimp only [edges, nEd, edRes] at hlen ⊢
    omega
  have hedges_getByte : ∀ u v, u < 32 → v < 32 →
      getByte edgeIdxNat (pairKey u v) =
        if canonPair (u, v) ∈ edges then edges.idxOf (canonPair (u, v)) + 1 else 0 := by
    intro u v hu hv
    have hes : edges.length < 255 := by
      rw [hedges_len]
      exact lt_of_le_of_lt hsz_ok.2.1 (by decide)
    have h := hedges_spec.2.2.2.2 (by simpa [edges, edRes] using hes) u v hu hv
    simpa [edges, edgeIdxNat, edRes, getByte_zero] using h
  -- Node index & mask
  set nmRes := buildNodeIdxAndMask 0 elems 0 0
  have hnodeBound : elems.length < 256 := lt_of_le_of_lt hsz_ok.1 (by decide)
  have hnm := buildNodeIdxAndMask_spec elems 0 0 0 helems_nd helems_lt
    (by simpa using hnodeBound) (fun _ _ => getByte_zero _)
  -- RawPairNat
  have hrd_pack_bounds :=
    rawDartPackingBounds (fs := fs) (st := st) hgdata hfb_parts hsz_ok hallDarts_eq hd_lt32
    hraw_spec
  have hrawNodup : allDarts.Nodup := by
    rw [hallDarts_eq]
    exact hnd_darts
  have hrawPair := buildRawPairNat_spec rawDarts 0 hrawNodup hrd_pack_bounds
    (fun _ _ => getWord32_zero _)
  -- Helper: `rawPairNat` lookup for ANY dart `d ∈ g.darts`!
  have hraw_lookup :=
    @rawPairLookup fs st hgdata hallDarts_eq hd_lt32 hnd_darts hraw_spec
    hrd_pack_bounds hrawPair
  -- Mask equalities
  set oldMask := buildBoolMask 0 fs.oldFlags 0
  set supMask := buildPairListMask fs.supEdges 0
  set flatMask := buildPairListMask fs.flatEdges 0
  set ge3Mask := buildPairListMask fs.ge3Pairs 0
  set geS8Mask := buildPairListMask fs.geS8Pairs 0
  have holdMask_eq : ∀ fi, bitTest oldMask fi = fs.oldFlags.getD fi false := buildBoolMask_zero
    fs.oldFlags
  have hsupMask_eq : ∀ {u v}, u < 32 → v < 32 → bitTest supMask (pairKey u v) = inPairs fs.supEdges
    (u, v) :=
    fun hu hv => buildPairListMask_zero fs.supEdges hu hv
  have hflatMask_eq : ∀ {u v}, u < 32 → v < 32 → bitTest flatMask (pairKey u v) = inPairs
    fs.flatEdges (u, v) :=
    fun hu hv => buildPairListMask_zero fs.flatEdges hu hv
  have hge3Mask_eq : ∀ {u v}, u < 32 → v < 32 → bitTest ge3Mask (pairKey u v) = inPairs fs.ge3Pairs
    (u, v) :=
    fun hu hv => buildPairListMask_zero fs.ge3Pairs hu hv
  have hgeS8Mask_eq : ∀ {u v}, u < 32 → v < 32 → bitTest geS8Mask (pairKey u v) = inPairs
    fs.geS8Pairs (u, v) :=
    fun hu hv => buildPairListMask_zero fs.geS8Pairs hu hv
  have heCls_eq :=
    cacheEdgeClass (fs := fs) hsupMask_eq hflatMask_eq
  have hgeS8_fast :=
    @guardedPairMask_eq geS8Mask fs.geS8Pairs hgeS8Mask_eq
  have hge3_fast :=
    @guardedPairMask_eq ge3Mask fs.ge3Pairs hge3Mask_eq
  have hq23_diag_fast := guardedQuad23Diag_eq fs
  have hq23_apex_fast := guardedQuad23Apex_eq fs
  -- Helpers for `denseVal` on all 8 regions!
  have hdv_yn :=
    @nodeIndexValue fs st hfb_parts hsz_ok helems_lt hnm
  have hdv_ye :=
    @edgeIndexValue fs st hfb_parts hsz_ok hallDarts_eq hd_lt32 hedges_spec
      hedges_len hedges_getByte
  have hdv_sol :=
    @solidAngleIndexValue fs st hfb_parts hsz_ok
  have hdv_tau :=
    @faceScoreIndexValue fs st hfb_parts hsz_ok
  have hdv_az :=
    @azimuthIndexValue fs st hfb_parts hsz_ok
  have hdv_rh :=
    @rhazimuthIndexValue fs st hfb_parts hsz_ok
  have hdarts_eq_L : g.darts = listOfDarts st.ctx.L := by
    unfold GraphData.darts GraphData.pairLists listOfDarts
    rw [hgdata, hfaces]; congr 1; apply List.map_congr_left
    intro f _; cases f <;> rfl
  have hdr_eq :=
    indexedDart_eq (fs := fs) (st := st) hallDarts_eq
  have hv_mem_elems :=
    @dartVertices_mem_elements fs st hgdata helems_fast
  have hdk_align :=
    filteredDarts_eq (fs := fs) (st := st) hgdata
  have hdk_len : ∀ k, (rawDarts.filter (fun rd => Nat.beq rd.flen k)).length = (g.dartsK k).length
    := by
    intro k; rw [← hdk_align k, List.length_map]
  have hdk_get :=
    filteredRawDartSpec (fs := fs) (st := st) hfaces hgdata hallDarts_eq hraw_spec hdr_eq hdk_align
    hdk_len
  -- Assemble ALL fields of `DenseCacheValid`!
  refine
    { faces_eq := hfaces
      nE_eq := by change elems.length = g.elements.length; rw [helems_eq]
      nF_eq := by change fs.faces.length = g.faces.length; rw [hgdata]
      nD_eq := by
        change rawDarts.length = g.darts.length
        rw [← hallDarts_eq]
        exact (List.length_map ..).symm
      nD3_eq := by change (List.map _ _).length = _; rw [List.length_map, hdk_len 3]
      nD4_eq := by change (List.map _ _).length = _; rw [List.length_map, hdk_len 4]
      nD5_eq := by change (List.map _ _).length = _; rw [List.length_map, hdk_len 5]
      nD6_eq := by change (List.map _ _).length = _; rw [List.length_map, hdk_len 6]
      nE_lt := hsz_ok.1
      nEd_lt := hsz_ok.2.1
      nF_lt := hfb_parts.1
      nD_lt := hsz_ok.2.2.1
      nVars_le := hsz_ok.2.2.2
      baseLn_eq := rfl
      baseRho_eq := rfl
      baseYe_eq := rfl
      baseSol_eq := rfl
      baseTau_eq := rfl
      baseAz_eq := rfl
      baseRh_eq := rfl
      nVars_eq := rfl
      elems_eq := helems_eq
      elems_lt := helems_lt
      elemMask_iff := fun v => by
        change bitTest nmRes.2 v = true ↔ v ∈ g.elements
        rw [hnm.1, bitTest_zero, Bool.false_eq_true, false_or, helems_eq]
      edges_len := hedges_len
      edgeClasses_eq :=
        cacheEdgeClasses (fs := fs) hedges_spec heCls_eq
      edges_mem := fun ei hei =>
        cacheEdgesMembership (fs := fs) (st := st) hallDarts_eq hedges_spec hedges_len ei hei
      edgeIdx_spec := fun {u v ei} hu hv hfind =>
        cacheEdgeIndexSpec (fs := fs) hedges_len hedges_getByte (u := u) (v := v) (ei := ei)
          hu hv hfind
      rawPair_spec := fun {u v} hu hv hbit =>
        cacheRawPairSpec (fs := fs) (st := st) hgdata hallDarts_eq hraw_spec hrd_pack_bounds
          hrawPair (u := u) (v := v) hu hv hbit
      nodeInfo_spec := fun i hi =>
        cacheNodeInfoSpec (fs := fs) (st := st) hfb_parts hsz_ok hallDarts_eq hraw_spec helems_eq
          hdv_az hdv_rh hdr_eq i hi
      faceInfo_spec := fun i hi =>
        cacheFaceInfoSpec (fs := fs) (st := st) hgdata hfb_parts hsz_ok hraw_spec holdMask_eq
          hdv_sol hdv_tau hdv_az hdv_rh hdr_eq i hi
      dartInfo_spec := fun i hi =>
        cacheDartInfoSpec (fs := fs) (st := st) hfb_parts hsz_ok hallDarts_eq hd_lt32 hraw_spec
          holdMask_eq heCls_eq hgeS8_fast hdv_yn hdv_ye hdv_az hdv_rh hdarts_eq_L hdr_eq
          hv_mem_elems i hi
      dk3_spec := fun i hi =>
        cacheTriangleDartSpec (fs := fs) (st := st) hfb_parts hsz_ok hallDarts_eq hd_lt32
          hnd_darts hraw_lookup holdMask_eq heCls_eq hq23_diag_fast hq23_apex_fast hdv_yn hdv_ye
          hdv_sol hdv_tau hdv_az hdv_rh hdarts_eq_L hdr_eq hv_mem_elems hdk_get i hi
      dk4_spec := fun i hi =>
        cacheQuadrilateralDartSpec (fs := fs) (st := st) hgdata hfb_parts hsz_ok hallDarts_eq
          hd_lt32 hraw_lookup holdMask_eq heCls_eq hgeS8_fast hge3_fast hdv_yn hdv_ye hdv_tau
          hdv_az hdarts_eq_L hv_mem_elems hdk_get i hi
      dk5_spec := fun i hi =>
        cachePentagonDartSpec (fs := fs) (st := st) hgdata hfb_parts hsz_ok holdMask_eq hdv_tau
          hdk_get i hi
      dk6_spec := fun i hi =>
        cacheHexagonDartSpec (fs := fs) (st := st) hfb_parts hsz_ok holdMask_eq hdv_tau hdk_get i
          hi }

end Kepler.Text.LP.DenseCore.Sound
