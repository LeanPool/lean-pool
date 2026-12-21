/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.DenseCore.SoundCache

/-!
# Sound Dyn

Kepler/Text/LP/DenseCore/SoundDyn.lean

  Dynamic 8-bitmask state validity (`DenseDynValid`), all 7 dynamic split
  preservation lemmas, and geometric `autoCloseBounds_geo_sound` (all 13 scalar bounds).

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
open Kepler.Text.LP.GeoCore.OrbitSums
open Kepler.Text.LP.GeoCore.TreeOKR2F
open Kepler.Text.LP.GeoCore.SplitTauPent
open Kepler.Text.LP.DenseCore.SplitMixed
open Kepler.Text.LP.DenseCore.Core
open Kepler.Text.LP.M25.Fleet.Sound

/-! ## §5 `DenseDynValid` & All 7 Dynamic Split Preservation Theorems -/

/-- Perimeter of a 3-face `[a, b, c]` in `st.ctx.L`. -/
noncomputable def facePerim3 (st : LpGeoState) (fi : Nat) : ℝ :=
  match st.ctx.L.getD fi [] with
  | [a, b, c] => dist (st.ctx.h a) (st.ctx.h b) + dist (st.ctx.h b) (st.ctx.h c) + dist (st.ctx.h c)
    (st.ctx.h a)
  | _ => 0

structure DenseDynValid (st : LpGeoState) (dgc : DenseGraphCache) (dps : DenseDynState) : Prop where
  ynGe218_spec  : ∀ v < 32, bitTest dps.ynGe218 v = true → (2.18 : ℝ) ≤ ‖st.ctx.h v‖
  ynLe218_spec  : ∀ v < 32, bitTest dps.ynLe218 v = true → ‖st.ctx.h v‖ ≤ (2.18 : ℝ)
  ynGe236_spec  : ∀ v < 32, bitTest dps.ynGe236 v = true → (2.36 : ℝ) ≤ ‖st.ctx.h v‖
  ynLe236_spec  : ∀ v < 32, bitTest dps.ynLe236 v = true → ‖st.ctx.h v‖ ≤ (2.36 : ℝ)
  yeGe225_spec  : ∀ ei < dgc.nEd, bitTest dps.yeGe225 ei = true →
    let e := dgc.edges.getD ei (0, 0); (2.25 : ℝ) ≤ dist (st.ctx.h e.1) (st.ctx.h e.2)
  yeLe225_spec  : ∀ ei < dgc.nEd, bitTest dps.yeLe225 ei = true →
    let e := dgc.edges.getD ei (0, 0); dist (st.ctx.h e.1) (st.ctx.h e.2) ≤ (2.25 : ℝ)
  triBig_spec   : ∀ fi < dgc.nF, bitTest dps.triBig fi = true → (6.25 : ℝ) ≤ facePerim3 st fi
  triSmall_spec : ∀ fi < dgc.nF, bitTest dps.triSmall fi = true → facePerim3 st fi ≤ (6.25 : ℝ)

theorem denseDynValid_empty (st : LpGeoState) (dgc : DenseGraphCache) :
    DenseDynValid st dgc DenseDynState.empty :=
  { ynGe218_spec := fun v _ h => by simp [DenseDynState.empty, bitTest_zero] at h
    ynLe218_spec := fun v _ h => by simp [DenseDynState.empty, bitTest_zero] at h
    ynGe236_spec := fun v _ h => by simp [DenseDynState.empty, bitTest_zero] at h
    ynLe236_spec := fun v _ h => by simp [DenseDynState.empty, bitTest_zero] at h
    yeGe225_spec := fun ei _ h => by simp [DenseDynState.empty, bitTest_zero] at h
    yeLe225_spec := fun ei _ h => by simp [DenseDynState.empty, bitTest_zero] at h
    triBig_spec := fun fi _ h => by simp [DenseDynState.empty, bitTest_zero] at h
    triSmall_spec := fun fi _ h => by simp [DenseDynState.empty, bitTest_zero] at h }

/-- On any 3-face `fi` containing dart `d`, `facePerim3 st fi` equals the exact sum of the 3 dart
edge lengths! -/
theorem facePerim3_of_tri_dart (st : LpGeoState) {fi : Nat} {a b c : Nat}
    (hf : st.ctx.L.getD fi [] = [a, b, c]) {u v w : Nat}
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (h1 : (u, v) ∈ Core.listPairs [a, b, c]) (h2 : (v, w) ∈ Core.listPairs [a, b, c])
    (h3 : (w, u) ∈ Core.listPairs [a, b, c]) :
    facePerim3 st fi = dist (st.ctx.h u) (st.ctx.h v) + dist (st.ctx.h v) (st.ctx.h w) + dist
      (st.ctx.h w) (st.ctx.h u) := by
  unfold facePerim3; rw [hf]; dsimp only
  have hp : Core.listPairs [a, b, c] = [(a, b), (b, c), (c, a)] := rfl
  rw [hp] at h1 h2 h3
  have hab := dist_comm (st.ctx.h a) (st.ctx.h b)
  have hbc := dist_comm (st.ctx.h b) (st.ctx.h c)
  have hca := dist_comm (st.ctx.h c) (st.ctx.h a)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1 h2 h3
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases h2 with ⟨h21, rfl⟩ | ⟨h21, rfl⟩ | ⟨h21, rfl⟩ <;>
  rcases h3 with ⟨h31, h32⟩ | ⟨h31, h32⟩ | ⟨h31, h32⟩ <;>
    (subst_vars; first | contradiction | linarith)

theorem findTriFace_sound {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) {v0 v1 v2 fi : Nat}
    (h : findTriFace dgc v0 v1 v2 = some fi) :
    fi < dgc.nF ∧
    (v0, v1) ∈ listOfDarts st.ctx.L ∧ (v1, v2) ∈ listOfDarts st.ctx.L ∧ (v2, v0) ∈ listOfDarts
      st.ctx.L ∧
    facePerim3 st fi = dist (st.ctx.h v0) (st.ctx.h v1) + dist (st.ctx.h v1) (st.ctx.h v2) + dist
      (st.ctx.h v2) (st.ctx.h v0) := by
  unfold findTriFace at h
  by_cases hb : (Nat.blt v0 32 && Nat.blt v1 32 && Nat.blt v2 32) = true
  · rw [ite_eq_left hb] at h
    simp only [Bool.and_eq_true, Nat.blt_eq] at hb
    dsimp only at h
    set w := getRawPairWord dgc.rawPairNat v0 v1
    by_cases hc : (Nat.beq (Nat.land w 1) 1 &&
        Nat.beq (Nat.land (Nat.shiftRight w 13) 127) 3 &&
        Nat.beq (Nat.land (Nat.shiftRight w 20) 31) v2 &&
        Nat.beq (Nat.land (Nat.shiftRight w 25) 31) v2) = true
    · rw [ite_eq_left hc, Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, Nat.beq_eq] at hc
      obtain ⟨h01_gd, hfi_eq, hfi_lt, hflen, hn2, hp1, hn1, hp2⟩ :=
        hcv.rawPair_spec hb.1.1 hb.1.2 hc.1.1.1
      set fi := Nat.land (Nat.shiftRight w 8) 31
      have hdarts_eq_L : st.ctx.gdata.darts = listOfDarts st.ctx.L := by
        unfold GraphData.darts GraphData.pairLists listOfDarts
        change (st.ctx.L.map GraphData.listPairs).flatten = _
        congr 1; apply List.map_congr_left; intro f _; cases f <;> rfl
      have h01_L : (v0, v1) ∈ listOfDarts st.ctx.L := hdarts_eq_L ▸ h01_gd
      have hnp := dart_next_prev_mem' st h01_L
      have h12_eq : st.ctx.gdata.nextDart (v0, v1) = (v1, v2) :=
        Prod.ext hn1 (by rw [← hn2, hc.1.2])
      have h20_eq : st.ctx.gdata.prevDart (v0, v1) = (v2, v0) :=
        Prod.ext (by rw [← hp1, hc.2]) hp2
      have hflen3 : (st.ctx.L.getD fi []).length = 3 := by
        change (st.ctx.gdata.faces.getD fi []).length = 3; rw [hfi_eq, ← hflen, hc.1.1.2]
      cases hfL : st.ctx.L.getD fi [] with
      | nil => rw [hfL] at hflen3; cases hflen3
      | cons a r1 => cases r1 with
        | nil => rw [hfL] at hflen3; cases hflen3
        | cons b r2 => cases r2 with
          | nil => rw [hfL] at hflen3; cases hflen3
          | cons c r3 => cases r3 with
            | cons _ _ => rw [hfL] at hflen3; simp at hflen3
            | nil =>
              have hfi_L : fi < st.ctx.L.length := by
                have : fi < st.ctx.gdata.faces.length := hcv.nF_eq ▸ hfi_lt; exact this
              have hmem_f : [a, b, c] ∈ st.ctx.L := by
                rw [← hfL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi_L,
                  Option.getD_some]
                exact List.getElem_mem hfi_L
              have h01_in : (v0, v1) ∈ Core.listPairs [a, b, c] := by
                have hfo := hfi_eq
                unfold GraphData.faceOf at hfo
                have hfi_pl : fi < st.ctx.gdata.pairLists.length := by simp [GraphData.pairLists];
                  exact hfi_L
                have hidx : st.ctx.gdata.pairLists.findIdx? (fun f => f.contains (v0, v1)) = some fi
                  := by
                  have hex : ∃ ps ∈ st.ctx.gdata.pairLists, ps.contains (v0, v1) = true := by
                    obtain ⟨ps, hps, hm⟩ := List.mem_flatten.mp h01_gd
                    exact ⟨ps, hps, List.contains_iff_mem.mpr hm⟩
                  have his : (st.ctx.gdata.pairLists.findIdx? (fun f => f.contains (v0, v1))).isSome
                    = true := by
                    rw [List.findIdx?_isSome]; exact List.any_eq_true.mpr hex
                  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp his
                  rw [hj] at hfo; simp only [Option.getD_some] at hfo; rw [hfo]; exact hj
                have hcont := (List.findIdx?_eq_some_iff_getElem.mp hidx).2.1
                have hm := List.contains_iff_mem.mp hcont
                have hpl_eq : st.ctx.gdata.pairLists[fi] = Core.listPairs [a, b, c] := by
                  have hlp : Core.listPairs [a, b, c] = GraphData.listPairs [a, b, c] := rfl
                  rw [hlp, ← hfL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi_L,
                    Option.getD_some]
                  simp only [GraphData.pairLists, List.getElem_map]; rfl
                rwa [hpl_eq] at hm
              have h01_asm : (v0, v1) ∈ Kepler.Assembly.listPairs [a, b, c] := h01_in
              have hff := Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hmem_f h01_asm
              have h12_in : (v1, v2) ∈ Core.listPairs [a, b, c] := by
                rw [← h12_eq]
                change ({ faces := st.ctx.L } : GraphData).nextDart (v0, v1) ∈
                  Kepler.Assembly.listPairs [a, b, c]
                rw [graphData_nextDart_eq_fList h01_L, fList, hff]
                exact nextEl_mem_of_mem h01_asm
              have h20_in : (v2, v0) ∈ Core.listPairs [a, b, c] := by
                rw [← h20_eq]
                change ({ faces := st.ctx.L } : GraphData).prevDart (v0, v1) ∈
                  Kepler.Assembly.listPairs [a, b, c]
                rw [graphData_prevDart_eq_prevEl h01_L, hff]
                exact prevEl_mem_of_mem h01_asm
              have hne_dart : ∀ {x y : Nat}, (x, y) ∈ listOfDarts st.ctx.L → x ≠ y := by
                intro x y hxy heq; subst heq
                have h2 : (2 : ℝ) ≤ dist (st.ctx.h x) (st.ctx.h x) := by
                  simpa [y6Fan, st.ctx.hgdec] using y6_lo st.ctx.hfan st.ctx.hlpfan.2.2.2.2
                    (st.ctx.g_mem_dart1 hxy)
                rw [dist_self] at h2; linarith
              exact ⟨hfi_lt, h01_L, h12_eq ▸ hnp.1, h20_eq ▸ hnp.2,
                facePerim3_of_tri_dart st hfL
                  (hne_dart h01_L) (hne_dart (h12_eq ▸ hnp.1)) (hne_dart (h20_eq ▸ hnp.2))
                  h01_in h12_in h20_in⟩
    · rw [ite_eq_right hc] at h; cases h
  · rw [ite_eq_right hb] at h; cases h

theorem findEdgeIdx_sound {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) {v0 v1 ei : Nat}
    (h : findEdgeIdx dgc v0 v1 = some ei) :
    ei < dgc.nEd ∧
    let e := dgc.edges.getD ei (0, 0)
    dist (st.ctx.h e.1) (st.ctx.h e.2) = dist (st.ctx.h v0) (st.ctx.h v1) := by
  have hb : (Nat.blt v0 32 && Nat.blt v1 32) = true := by
    by_contra hnb
    have h0 := h
    unfold findEdgeIdx at h0
    rw [ite_eq_right hnb] at h0; cases h0
  simp only [Bool.and_eq_true, Nat.blt_eq] at hb
  obtain ⟨hlt, hpair⟩ := hcv.edgeIdx_spec hb.1 hb.2 h
  refine ⟨hlt, ?_⟩
  dsimp only at hpair ⊢
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, dist_comm]

theorem denseDynValid_addTriBig {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    {dps : DenseDynState} (hcv : DenseCacheValid st fs dgc) (hdv : DenseDynValid st dgc dps)
    {v0 v1 v2 fi : Nat} (htri : findTriFace dgc v0 v1 v2 = some fi)
    (hbig : (6.25 : ℝ) ≤ dist (st.ctx.h v0) (st.ctx.h v1) + dist (st.ctx.h v1) (st.ctx.h v2) + dist
      (st.ctx.h v2) (st.ctx.h v0)) :
    DenseDynValid st dgc (dps.addTriBig fi) :=
  { hdv with
    triBig_spec := fun fi' hfi' hb => by
      rcases (bitTest_setBit _ _ _).mp hb with h0 | rfl
      · exact hdv.triBig_spec fi' hfi' h0
      · rw [(findTriFace_sound hcv htri).2.2.2.2]; exact hbig }

theorem denseDynValid_addTriSmall {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    {dps : DenseDynState} (hcv : DenseCacheValid st fs dgc) (hdv : DenseDynValid st dgc dps)
    {v0 v1 v2 fi e01 e12 e20 : Nat} (htri : findTriFace dgc v0 v1 v2 = some fi)
    (he01 : findEdgeIdx dgc v0 v1 = some e01) (he12 : findEdgeIdx dgc v1 v2 = some e12)
    (he20 : findEdgeIdx dgc v2 v0 = some e20)
    (hsm : dist (st.ctx.h v0) (st.ctx.h v1) + dist (st.ctx.h v1) (st.ctx.h v2) + dist (st.ctx.h v2)
      (st.ctx.h v0) ≤ (6.25 : ℝ))
    (h01 : dist (st.ctx.h v0) (st.ctx.h v1) ≤ 2.25)
    (h12 : dist (st.ctx.h v1) (st.ctx.h v2) ≤ 2.25)
    (h20 : dist (st.ctx.h v2) (st.ctx.h v0) ≤ 2.25) :
    DenseDynValid st dgc (dps.addTriSmall fi e01 e12 e20) :=
  { hdv with
    triSmall_spec := fun fi' hfi' hb => by
      rcases (bitTest_setBit _ _ _).mp hb with h0 | rfl
      · exact hdv.triSmall_spec fi' hfi' h0
      · rw [(findTriFace_sound hcv htri).2.2.2.2]; exact hsm
    yeLe225_spec := fun ei hei hb => by
      rcases (bitTest_setBit _ _ _).mp hb with hb1 | rfl
      · rcases (bitTest_setBit _ _ _).mp hb1 with hb2 | rfl
        · rcases (bitTest_setBit _ _ _).mp hb2 with hb3 | rfl
          · exact hdv.yeLe225_spec ei hei hb3
          · dsimp only; rw [(findEdgeIdx_sound hcv he01).2]; exact h01
        · dsimp only; rw [(findEdgeIdx_sound hcv he12).2]; exact h12
      · dsimp only; rw [(findEdgeIdx_sound hcv he20).2]; exact h20 }

theorem denseDynValid_addYnGe218 {st : LpGeoState} {dgc : DenseGraphCache} {dps : DenseDynState}
    (hdv : DenseDynValid st dgc dps) {v : Nat} (h : (2.18 : ℝ) ≤ ‖st.ctx.h v‖) :
    DenseDynValid st dgc (dps.addYnGe218 v) :=
  { hdv with
    ynGe218_spec := fun k hk hb => by
      rcases (bitTest_setBit _ _ _).mp hb with h0 | rfl
      · exact hdv.ynGe218_spec k hk h0
      · exact h }

theorem denseDynValid_addYnLe218 {st : LpGeoState} {dgc : DenseGraphCache} {dps : DenseDynState}
    (hdv : DenseDynValid st dgc dps) {v : Nat} (h : ‖st.ctx.h v‖ ≤ (2.18 : ℝ)) :
    DenseDynValid st dgc (dps.addYnLe218 v) :=
  { hdv with
    ynLe218_spec := fun k hk hb => by
      rcases (bitTest_setBit _ _ _).mp hb with h0 | rfl
      · exact hdv.ynLe218_spec k hk h0
      · exact h
    ynLe236_spec := fun k hk hb => by
      rcases (bitTest_setBit _ _ _).mp hb with h0 | rfl
      · exact hdv.ynLe236_spec k hk h0
      · linarith }

theorem denseDynValid_addYnLe236 {st : LpGeoState} {dgc : DenseGraphCache} {dps : DenseDynState}
    (hdv : DenseDynValid st dgc dps) {v : Nat} (h : ‖st.ctx.h v‖ ≤ (2.36 : ℝ)) :
    DenseDynValid st dgc (dps.addYnLe236 v) :=
  { hdv with
    ynLe236_spec := fun k hk hb => by
      rcases (bitTest_setBit _ _ _).mp hb with h0 | rfl
      · exact hdv.ynLe236_spec k hk h0
      · exact h }

theorem denseDynValid_addYnGe236 {st : LpGeoState} {dgc : DenseGraphCache} {dps : DenseDynState}
    (hdv : DenseDynValid st dgc dps) {v : Nat} (h : (2.36 : ℝ) ≤ ‖st.ctx.h v‖) :
    DenseDynValid st dgc (dps.addYnGe236 v) :=
  { hdv with
    ynGe236_spec := fun k hk hb => by
      rcases (bitTest_setBit _ _ _).mp hb with h0 | rfl
      · exact hdv.ynGe236_spec k hk h0
      · exact h
    ynGe218_spec := fun k hk hb => by
      rcases (bitTest_setBit _ _ _).mp hb with h0 | rfl
      · exact hdv.ynGe218_spec k hk h0
      · linarith }

theorem denseDynValid_addYeGe225 {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    {dps : DenseDynState} (hcv : DenseCacheValid st fs dgc) (hdv : DenseDynValid st dgc dps)
    {v0 v1 e01 : Nat} (he : findEdgeIdx dgc v0 v1 = some e01)
    (h : (2.25 : ℝ) ≤ dist (st.ctx.h v0) (st.ctx.h v1)) :
    DenseDynValid st dgc (dps.addYeGe225 e01) :=
  { hdv with
    yeGe225_spec := fun ei hei hb => by
      rcases (bitTest_setBit _ _ _).mp hb with h0 | rfl
      · exact hdv.yeGe225_spec ei hei h0
      · dsimp only; rw [(findEdgeIdx_sound hcv he).2]; exact h }

theorem denseDynValid_addYeLe225 {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    {dps : DenseDynState} (hcv : DenseCacheValid st fs dgc) (hdv : DenseDynValid st dgc dps)
    {v0 v1 e01 : Nat} (he : findEdgeIdx dgc v0 v1 = some e01)
    (h : dist (st.ctx.h v0) (st.ctx.h v1) ≤ (2.25 : ℝ)) :
    DenseDynValid st dgc (dps.addYeLe225 e01) :=
  { hdv with
    yeLe225_spec := fun ei hei hb => by
      rcases (bitTest_setBit _ _ _).mp hb with h0 | rfl
      · exact hdv.yeLe225_spec ei hei h0
      · dsimp only; rw [(findEdgeIdx_sound hcv he).2]; exact h }

theorem denseDynValid_addMid {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    {dps : DenseDynState} (hcv : DenseCacheValid st fs dgc) (hdv : DenseDynValid st dgc dps)
    {vi vj : Nat} (hi : ‖st.ctx.h vi‖ ≤ (2.36 : ℝ)) (hj : ‖st.ctx.h vj‖ ≤ (2.36 : ℝ))
    (hoth : ∀ k ∈ st.ctx.gdata.elements, k ≠ vi → k ≠ vj → ‖st.ctx.h k‖ ≤ (2.18 : ℝ)) :
    DenseDynValid st dgc (dps.addMid dgc.elemMask vi vj) :=
  { hdv with
    ynLe236_spec := fun k hk hb => by
      rcases (bitTest_lor _ _ _).mp hb with h0 | hm
      · exact hdv.ynLe236_spec k hk h0
      · have hkm := (hcv.elemMask_iff k).mp hm
        by_cases h1 : k = vi
        · subst h1; exact hi
        · by_cases h2 : k = vj
          · subst h2; exact hj
          · linarith [hoth k hkm h1 h2]
    ynLe218_spec := fun k hk hb => by
      rcases (bitTest_lor _ _ _).mp hb with h0 | hm
      · exact hdv.ynLe218_spec k hk h0
      · obtain ⟨hm1, hne2⟩ := (bitTest_clearBit32 _ _ k hk).mp hm
        obtain ⟨hm2, hne1⟩ := (bitTest_clearBit32 _ _ k hk).mp hm1
        exact hoth k ((hcv.elemMask_iff k).mp hm2) hne1 hne2 }

theorem denseDynValid_addHigh {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    {dps : DenseDynState} (hcv : DenseCacheValid st fs dgc) (hdv : DenseDynValid st dgc dps)
    {vi : Nat} (hoth : ∀ k ∈ st.ctx.gdata.elements, k ≠ vi → ‖st.ctx.h k‖ ≤ (2.18 : ℝ)) :
    DenseDynValid st dgc (dps.addHigh dgc.elemMask vi) :=
  { hdv with
    ynLe218_spec := fun k hk hb => by
      rcases (bitTest_lor _ _ _).mp hb with h0 | hm
      · exact hdv.ynLe218_spec k hk h0
      · obtain ⟨hm1, hne⟩ := (bitTest_clearBit32 _ _ k hk).mp hm
        exact hoth k ((hcv.elemMask_iff k).mp hm1) hne
    ynLe236_spec := fun k hk hb => by
      rcases (bitTest_lor _ _ _).mp hb with h0 | hm
      · exact hdv.ynLe236_spec k hk h0
      · obtain ⟨hm1, hne⟩ := (bitTest_clearBit32 _ _ k hk).mp hm
        linarith [hoth k ((hcv.elemMask_iff k).mp hm1) hne] }

/-! ## §6 Geometric `autoCloseBounds_geo_sound` (All 13 Scalar Bounds) -/

private theorem selP_scale_bounds (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7) :
    let S : ℝ := ((selP p 1000 10000 100000 1000000 10000000 : Nat) : ℝ)
    S = (10 : ℝ) ^ p ∧
    ((selP p 2000 20000 200000 2000000 20000000 : Nat) : ℝ) = S * 2 ∧
    ((selP p 2180 21800 218000 2180000 21800000 : Nat) : ℝ) = S * 2.18 ∧
    ((selP p 2250 22500 225000 2250000 22500000 : Nat) : ℝ) = S * 2.25 ∧
    ((selP p 2360 23600 236000 2360000 23600000 : Nat) : ℝ) = S * 2.36 ∧
    ((selP p 2520 25200 252000 2520000 25200000 : Nat) : ℝ) = S * 2.52 ∧
    ((selP p 3000 30000 300000 3000000 30000000 : Nat) : ℝ) = S * 3 ∧
    ((selP p 2828 28284 282842 2828427 28284271 : Nat) : ℝ) ≤ S * sqrt8 ∧
    S * sqrt8 ≤ ((selP p 2829 28285 282843 2828428 28284272 : Nat) : ℝ) ∧
    S * (1 + lpConst1) ≤ ((selP p 1176 11755 117548 1175480 11754797 : Nat) : ℝ) ∧
    S * Real.pi ≤ ((selP p 3142 31416 314160 3141593 31415927 : Nat) : ℝ) ∧
    S * (4 * Real.pi) ≤ ((selP p 12567 125664 1256638 12566371 125663707 : Nat) : ℝ) ∧
    S * (Real.pi + sol0) ≤ ((selP p 3693 36929 369288 3692879 36928783 : Nat) : ℝ) ∧
    S * 1.541 ≤ ((selP p 1541 15410 154100 1541000 15410000 : Nat) : ℝ) := by
  have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  have hpi := pi_bounds_d20
  have hsol := sol0_bounds_d18
  have hspi := lpConst1_bounds_d18
  have hs8 := sqrt8_bounds_d18
  have hpiL : ((piLoQ : ℚ) : ℝ) = 3.14159265358979323846 := by unfold piLoQ; norm_num
  have hpiH : ((piHiQ : ℚ) : ℝ) = 3.14159265358979323847 := by unfold piHiQ; norm_num
  have hs0H : ((sol0HiQ : ℚ) : ℝ) = 0.551285598432530811 := by unfold sol0HiQ; norm_num
  have hspH : ((spiHiQ : ℚ) : ℝ) = 0.175479656091821813 := by unfold spiHiQ; norm_num
  have hs8L : ((s8LoQ : ℚ) : ℝ) = 2.828427124746190097 := by unfold s8LoQ; norm_num
  have hs8H : ((s8HiQ : ℚ) : ℝ) = 2.828427124746190098 := by unfold s8HiQ; norm_num
  have hs8eq : sqrt8 = Real.sqrt 8 := rfl
  rw [hpiL, hpiH] at hpi; rw [hs0H] at hsol; rw [hspH] at hspi; rw [hs8L, hs8H, ← hs8eq] at hs8
  rcases hp5 with rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num [selP], by norm_num [selP], by norm_num [selP], by norm_num [selP],
      by norm_num [selP], by norm_num [selP], by norm_num [selP],
      by unfold selP; norm_num; linarith, by unfold selP; norm_num; linarith,
      by unfold selP; norm_num; linarith, by unfold selP; norm_num; linarith,
      by unfold selP; norm_num; linarith, by unfold selP; norm_num; linarith,
      by norm_num [selP]⟩

private theorem autoCloseBounds_node_bounds {st : LpGeoState} {fs : DenseFaceState}
    {dgc : DenseGraphCache} (hcv : DenseCacheValid st fs dgc)
    {dps : DenseDynState} (hdv : DenseDynValid st dgc dps)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7) (j : Nat) (hj : j < dgc.elems.length) :
    let S : ℝ := (10 : ℝ) ^ p
    let v := dgc.elems[j]
    let loYn := if bitTest dps.ynGe236 v then selP p 2360 23600 236000 2360000 23600000
                else if bitTest dps.ynGe218 v then selP p 2180 21800 218000 2180000 21800000
                else selP p 2000 20000 200000 2000000 20000000
    let hiYn := if bitTest dps.ynLe218 v then selP p 2180 21800 218000 2180000 21800000
                else if bitTest dps.ynLe236 v then selP p 2360 23600 236000 2360000 23600000
                else selP p 2520 25200 252000 2520000 25200000
    ((loYn : ℝ) ≤ S * denseVal st dgc (0 + j) ∧ S * denseVal st dgc (0 + j) ≤ (hiYn : ℝ)) ∧
    ((0 : ℝ) ≤ S * denseVal st dgc (dgc.baseLn + (0 + j)) ∧
      S * denseVal st dgc (dgc.baseLn + (0 + j)) ≤ ((selP p 1000 10000 100000 1000000 10000000 :
        Nat) : ℝ)) ∧
    (((selP p 1000 10000 100000 1000000 10000000 : Nat) : ℝ) ≤ S * denseVal st dgc (dgc.baseRho + (0
      + j)) ∧
      S * denseVal st dgc (dgc.baseRho + (0 + j)) ≤ ((selP p 1176 11755 117548 1175480 11754797 :
        Nat) : ℝ)) := by
  have hsc := selP_scale_bounds p hp
  set S : ℝ := (10 : ℝ) ^ p
  have hSpos : (0 : ℝ) < S := by positivity
  have hS_eq : ((selP p 1000 10000 100000 1000000 10000000 : Nat) : ℝ) = S := hsc.1
  dsimp only at hsc
  rw [hS_eq] at hsc
  have hjE : j < dgc.nE := by simpa [hcv.elems_eq, hcv.nE_eq] using hj
  have hv32 : dgc.elems[j] < 32 := hcv.elems_lt _ (List.getElem_mem hj)
  have hveq : dgc.elems.getD j 0 = dgc.elems[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have hjm : j ∈ nodeIdx st.ctx.gdata := List.mem_range.mpr (hcv.nE_eq ▸ hjE)
  have hel_eq : el st.ctx.gdata j = dgc.elems[j] := by
    unfold el; rw [← hcv.elems_eq, hveq]
  have hyn_dv : denseVal st dgc (0 + j) = ‖st.ctx.h dgc.elems[j]‖ := by
    unfold denseVal; rw [Nat.zero_add, ite_eq_left hjE, hveq]; rfl
  have hln_dv : denseVal st dgc (dgc.baseLn + (0 + j)) = st.ctx.P (.inl (.ln (el st.ctx.gdata j)))
    := by
    unfold denseVal; rw [Nat.zero_add, ite_eq_right (by have := hcv.baseLn_eq; omega),
      ite_eq_left (by have := hcv.baseLn_eq; have := hcv.baseRho_eq; omega),
      show dgc.baseLn + j - dgc.baseLn = j by omega, hveq, hel_eq]
  have hrho_dv : denseVal st dgc (dgc.baseRho + (0 + j)) = st.ctx.P (.inl (.rho (el st.ctx.gdata
    j))) := by
    unfold denseVal; rw [Nat.zero_add, ite_eq_right (by have := hcv.baseLn_eq; have :=
      hcv.baseRho_eq; omega),
      ite_eq_right (by have := hcv.baseLn_eq; have := hcv.baseRho_eq; omega),
      ite_eq_left (by have := hcv.baseLn_eq; have := hcv.baseRho_eq; have := hcv.baseYe_eq; omega),
      show dgc.baseRho + j - dgc.baseRho = j by omega, hveq, hel_eq]
  have hyn_lo := mSatRX_uncondHead st.ctx (f := .inl .yn_lo) (by decide) hjm
  have hyn_hi := mSatRX_uncondHead st.ctx (f := .inl .yn_hi) (by decide) hjm
  have hln_lo := mSatRX_uncondHead st.ctx (f := .inl .ln_lo) (by decide) hjm
  have hln_hi := mSatRX_uncondHead st.ctx (f := .inl .ln_hi) (by decide) hjm
  have hrho_lo := mSatRX_uncondHead st.ctx (f := .inl .rho_lo) (by decide) hjm
  have hrho_hi := mSatRX_uncondHead st.ctx (f := .inl .rho_hi) (by decide) hjm
  simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf, lsumR,
    List.map_cons, List.map_nil, add_zero, neg_mul, one_mul,
    Rat.cast_neg, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat] at hyn_lo hyn_hi hln_lo hln_hi
      hrho_lo hrho_hi
  norm_num at hyn_lo hyn_hi hln_lo hln_hi hrho_lo hrho_hi
  rw [hel_eq] at hyn_lo hyn_hi
  change (2 : ℝ) ≤ ‖st.ctx.h dgc.elems[j]‖ at hyn_lo
  change ‖st.ctx.h dgc.elems[j]‖ ≤ (63 / 25 : ℝ) at hyn_hi
  rw [hyn_dv, hln_dv, hrho_dv]
  refine ⟨⟨?_, ?_⟩, ⟨by nlinarith, by nlinarith [hS_eq]⟩, ⟨by nlinarith [hS_eq], by nlinarith
    [hsc.2.2.2.2.2.2.2.2.2.1]⟩⟩
  · by_cases h236 : bitTest dps.ynGe236 dgc.elems[j] = true
    · rw [ite_eq_left h236, hsc.2.2.2.2.1]
      exact mul_le_mul_of_nonneg_left (hdv.ynGe236_spec _ hv32 h236) (le_of_lt hSpos)
    · rw [ite_eq_right h236]
      by_cases h218 : bitTest dps.ynGe218 dgc.elems[j] = true
      · rw [ite_eq_left h218, hsc.2.2.1]
        exact mul_le_mul_of_nonneg_left (hdv.ynGe218_spec _ hv32 h218) (le_of_lt hSpos)
      · rw [ite_eq_right h218, hsc.2.1]; nlinarith
  · by_cases h218 : bitTest dps.ynLe218 dgc.elems[j] = true
    · rw [ite_eq_left h218, hsc.2.2.1]
      exact mul_le_mul_of_nonneg_left (hdv.ynLe218_spec _ hv32 h218) (le_of_lt hSpos)
    · rw [ite_eq_right h218]
      by_cases h236 : bitTest dps.ynLe236 dgc.elems[j] = true
      · rw [ite_eq_left h236, hsc.2.2.2.2.1]
        exact mul_le_mul_of_nonneg_left (hdv.ynLe236_spec _ hv32 h236) (le_of_lt hSpos)
      · rw [ite_eq_right h236, hsc.2.2.2.2.2.1]; nlinarith

private theorem autoCloseBounds_edge_bounds {st0 : LpGeoState} {fs : DenseFaceState} {st :
  LpGeoState}
    (hpv : PathStateValid st0 (toM25PS fs) st)
    {dgc : DenseGraphCache} (hcv : DenseCacheValid st fs dgc)
    {dps : DenseDynState} (hdv : DenseDynValid st dgc dps)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7) (j : Nat) (hj : j < dgc.edgeClasses.length) :
    let S : ℝ := (10 : ℝ) ^ p
    let ec := dgc.edgeClasses[j]
    let lh :=
      if Nat.beq ec 2 then (selP p 2828 28284 282842 2828427 28284271, selP p 3000 30000 300000
        3000000 30000000)
      else if Nat.beq ec 1 then (selP p 2520 25200 252000 2520000 25200000, selP p 2829 28285 282843
        2828428 28284272)
      else (if bitTest dps.yeGe225 (0 + j) then selP p 2250 22500 225000 2250000 22500000
            else selP p 2000 20000 200000 2000000 20000000,
            if bitTest dps.yeLe225 (0 + j) then selP p 2250 22500 225000 2250000 22500000
            else selP p 2520 25200 252000 2520000 25200000)
    (lh.1 : ℝ) ≤ S * denseVal st dgc (dgc.baseYe + (0 + j)) ∧
    S * denseVal st dgc (dgc.baseYe + (0 + j)) ≤ (lh.2 : ℝ) := by
  have hsc := selP_scale_bounds p hp
  set S : ℝ := (10 : ℝ) ^ p
  have hSpos : (0 : ℝ) < S := by positivity
  have hS_eq : ((selP p 1000 10000 100000 1000000 10000000 : Nat) : ℝ) = S := hsc.1
  dsimp only at hsc
  rw [hS_eq] at hsc
  have hjEd : j < dgc.nEd := by rw [hcv.edgeClasses_eq, List.length_map, hcv.edges_len] at hj; exact
    hj
  have hye_dv : denseVal st dgc (dgc.baseYe + (0 + j)) =
      dist (st.ctx.h (dgc.edges.getD j (0, 0)).1) (st.ctx.h (dgc.edges.getD j (0, 0)).2) := by
    unfold denseVal; rw [Nat.zero_add,
      ite_eq_right (by have := hcv.baseLn_eq; have := hcv.baseRho_eq; have := hcv.baseYe_eq; omega),
      ite_eq_right (by have := hcv.baseLn_eq; have := hcv.baseRho_eq; have := hcv.baseYe_eq; omega),
      ite_eq_right (by have := hcv.baseLn_eq; have := hcv.baseRho_eq; have := hcv.baseYe_eq; omega),
      ite_eq_left (by have := hcv.baseSol_eq; omega),
      show dgc.baseYe + j - dgc.baseYe = j by omega]
  obtain ⟨d, hd_mem, hde⟩ := hcv.edges_mem j hjEd
  have hdarts_eq_L : st.ctx.gdata.darts = listOfDarts st.ctx.L := by
    unfold GraphData.darts GraphData.pairLists listOfDarts
    change (st.ctx.L.map GraphData.listPairs).flatten = _
    congr 1; apply List.map_congr_left; intro f _; cases f <;> rfl
  have hd_L : d ∈ listOfDarts st.ctx.L := hdarts_eq_L ▸ hd_mem
  have hdist_eq : dist (st.ctx.h (dgc.edges.getD j (0, 0)).1) (st.ctx.h (dgc.edges.getD j (0, 0)).2)
    =
      dist (st.ctx.h d.1) (st.ctx.h d.2) := by
    rcases hde with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, dist_comm]
  have hec_eq : dgc.edgeClasses[j] = Core.edgeClass fs d := by
    have h1 : dgc.edgeClasses[j] = Core.edgeClass fs (dgc.edges.getD j (0, 0)) := by
      simp only [hcv.edgeClasses_eq, List.getElem_map]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hcv.edges_len ▸ hjEd),
        Option.getD_some]
    rw [h1]
    unfold Core.edgeClass Core.inPairs Core.uPairEq
    rcases hde with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rw [Prod.ext h1' h2']
    · have hcomm : ∀ (l : List (Nat × Nat)),
          l.any (fun p => (Nat.beq p.1 (dgc.edges.getD j (0, 0)).1 && Nat.beq p.2 (dgc.edges.getD j
            (0, 0)).2) ||
            (Nat.beq p.1 (dgc.edges.getD j (0, 0)).2 && Nat.beq p.2 (dgc.edges.getD j (0, 0)).1)) =
          l.any (fun p => (Nat.beq p.1 d.1 && Nat.beq p.2 d.2) || (Nat.beq p.1 d.2 && Nat.beq p.2
            d.1)) := by
        intro l; congr 1; funext p; rw [h1', h2', Bool.or_comm]
      rw [hcomm, hcomm]
  have heb := hpv.edgeClass_bounds hd_L
  rw [hye_dv, hec_eq]
  dsimp only
  by_cases h2 : Nat.beq (Core.edgeClass fs d) 2 = true
  · rw [ite_eq_left h2]
    have hsup := heb.2.2 (by rw [← edgeClass_eq_m25]; exact Nat.beq_eq.mp h2)
    rw [hdist_eq]
    exact ⟨by linarith [hsc.2.2.2.2.2.2.2.1, mul_le_mul_of_nonneg_left hsup.1 (le_of_lt hSpos)],
           by rw [hsc.2.2.2.2.2.2.1]; nlinarith [hsup.2]⟩
  · rw [ite_eq_right h2]
    by_cases h1 : Nat.beq (Core.edgeClass fs d) 1 = true
    · rw [ite_eq_left h1]
      have hfl := heb.2.1 (by rw [← edgeClass_eq_m25]; exact Nat.beq_eq.mp h1)
      rw [hdist_eq]
      exact ⟨by rw [hsc.2.2.2.2.2.1]; nlinarith [hfl.1],
             by linarith [hsc.2.2.2.2.2.2.2.2.1, mul_le_mul_of_nonneg_left hfl.2 (le_of_lt hSpos)]⟩
    · rw [ite_eq_right h1]
      have hec0 : Kepler.Text.LP.M25.Fleet.Core.edgeClass (toM25PS fs) d = 0 := by
        rw [← edgeClass_eq_m25]
        unfold Core.edgeClass at h1 h2 ⊢
        by_cases hs : Core.inPairs fs.supEdges d = true
        · rw [ite_eq_left hs] at h2; exact absurd rfl h2
        · rw [ite_eq_right hs] at h1 ⊢
          by_cases hf : Core.inPairs fs.flatEdges d = true
          · rw [ite_eq_left hf] at h1; exact absurd rfl h1
          · rw [ite_eq_right hf]
      have hstd := (heb.1 hec0).2
      constructor
      · by_cases hg : bitTest dps.yeGe225 (0 + j) = true
        · rw [ite_eq_left hg, hsc.2.2.2.1]
          exact mul_le_mul_of_nonneg_left (hdv.yeGe225_spec j hjEd (by simpa using hg)) (le_of_lt
            hSpos)
        · rw [ite_eq_right hg, hsc.2.1, hdist_eq]; nlinarith [hstd.1]
      · by_cases hl : bitTest dps.yeLe225 (0 + j) = true
        · rw [ite_eq_left hl, hsc.2.2.2.1]
          exact mul_le_mul_of_nonneg_left (hdv.yeLe225_spec j hjEd (by simpa using hl)) (le_of_lt
            hSpos)
        · rw [ite_eq_right hl, hsc.2.2.2.2.2.1, hdist_eq]; nlinarith [hstd.2]

private theorem autoCloseBounds_face_dart_bounds {st : LpGeoState} {fs : DenseFaceState}
    {dgc : DenseGraphCache} (hcv : DenseCacheValid st fs dgc)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7) :
    let S : ℝ := (10 : ℝ) ^ p
    (∀ i < dgc.nF,
      ((0 : Nat) : ℝ) ≤ S * denseVal st dgc (dgc.baseSol + i) ∧
      S * denseVal st dgc (dgc.baseSol + i) ≤ ((selP p 12567 125664 1256638 12566371 125663707 :
        Nat) : ℝ)) ∧
    (∀ i < dgc.nF,
      ((0 : Nat) : ℝ) ≤ S * denseVal st dgc (dgc.baseTau + i) ∧
      S * denseVal st dgc (dgc.baseTau + i) ≤ ((selP p 1541 15410 154100 1541000 15410000 : Nat) :
        ℝ)) ∧
    (∀ i < dgc.nD,
      ((0 : Nat) : ℝ) ≤ S * denseVal st dgc (dgc.baseAz + i) ∧
      S * denseVal st dgc (dgc.baseAz + i) ≤ ((selP p 3142 31416 314160 3141593 31415927 : Nat) :
        ℝ)) ∧
    (∀ i < dgc.nD,
      ((0 : Nat) : ℝ) ≤ S * denseVal st dgc (dgc.baseRh + i) ∧
      S * denseVal st dgc (dgc.baseRh + i) ≤ ((selP p 3693 36929 369288 3692879 36928783 : Nat) :
        ℝ)) := by
  have hsc := selP_scale_bounds p hp
  set S : ℝ := (10 : ℝ) ^ p
  have hSpos : (0 : ℝ) < S := by positivity
  have hS_eq : ((selP p 1000 10000 100000 1000000 10000000 : Nat) : ℝ) = S := hsc.1
  dsimp only at hsc
  rw [hS_eq] at hsc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have hdv : denseVal st dgc (dgc.baseSol + i) = st.ctx.P (.inl (.sol i)) := by
      unfold denseVal
      rw [ite_eq_right (by have := hcv.baseLn_eq; have := hcv.baseRho_eq; have := hcv.baseYe_eq;
        have := hcv.baseSol_eq; omega),
        ite_eq_right (by have := hcv.baseRho_eq; have := hcv.baseYe_eq; have := hcv.baseSol_eq;
          omega),
        ite_eq_right (by have := hcv.baseYe_eq; have := hcv.baseSol_eq; omega),
        ite_eq_right (by omega), ite_eq_left (by have := hcv.baseTau_eq; omega),
        show dgc.baseSol + i - dgc.baseSol = i by omega]
    have him : i ∈ faceIdx st.ctx.gdata := List.mem_range.mpr (hcv.nF_eq ▸ hi)
    have hlo := mSatRX_uncondHead st.ctx (f := .sol_lo) (by decide) him
    have hhi := mSatRX_uncondOrbit st.ctx (f := .sol_hi) (by decide) him
    simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, lsumR,
      List.map_cons, List.map_nil, add_zero, neg_mul, one_mul,
      Rat.cast_neg, Rat.cast_one, Rat.cast_zero] at hlo hhi
    rw [hdv, Nat.cast_zero]
    exact ⟨by nlinarith, by linarith [hsc.2.2.2.2.2.2.2.2.2.2.2.1, mul_le_mul_of_nonneg_left hhi
      (le_of_lt hSpos)]⟩
  · intro i hi
    have hdv : denseVal st dgc (dgc.baseTau + i) = st.ctx.P (.inl (.tau i)) := by
      unfold denseVal
      rw [ite_eq_right (by have := hcv.baseLn_eq; have := hcv.baseRho_eq; have := hcv.baseYe_eq;
        have := hcv.baseSol_eq; have := hcv.baseTau_eq; omega),
        ite_eq_right (by have := hcv.baseRho_eq; have := hcv.baseYe_eq; have := hcv.baseSol_eq; have
          := hcv.baseTau_eq; omega),
        ite_eq_right (by have := hcv.baseYe_eq; have := hcv.baseSol_eq; have := hcv.baseTau_eq;
          omega),
        ite_eq_right (by have := hcv.baseTau_eq; omega), ite_eq_right (by omega), ite_eq_left (by
          have := hcv.baseAz_eq; omega),
        show dgc.baseTau + i - dgc.baseTau = i by omega]
    have him : i ∈ faceIdx st.ctx.gdata := List.mem_range.mpr (hcv.nF_eq ▸ hi)
    have hlo := mSatRX_uncondHead st.ctx (f := .inl .tau_lo) (by decide) him
    have hhi := mSatRX_tau_hi_gen st him
    simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf, lsumR,
      List.map_cons, List.map_nil, add_zero, neg_mul, one_mul,
      Rat.cast_neg, Rat.cast_one, Rat.cast_zero] at hlo hhi
    norm_num [tgtM] at hhi
    rw [hdv, Nat.cast_zero]
    exact ⟨by nlinarith, by linarith [hsc.2.2.2.2.2.2.2.2.2.2.2.2.2, mul_le_mul_of_nonneg_left hhi
      (le_of_lt hSpos)]⟩
  · intro i hi
    have hdv : denseVal st dgc (dgc.baseAz + i) = st.ctx.P (.inl (.azim (dr st.ctx.gdata i))) := by
      unfold denseVal
      rw [ite_eq_right (by have := hcv.baseLn_eq; have := hcv.baseRho_eq; have := hcv.baseYe_eq;
        have := hcv.baseSol_eq; have := hcv.baseTau_eq; have := hcv.baseAz_eq; omega),
        ite_eq_right (by have := hcv.baseRho_eq; have := hcv.baseYe_eq; have := hcv.baseSol_eq; have
          := hcv.baseTau_eq; have := hcv.baseAz_eq; omega),
        ite_eq_right (by have := hcv.baseYe_eq; have := hcv.baseSol_eq; have := hcv.baseTau_eq; have
          := hcv.baseAz_eq; omega),
        ite_eq_right (by have := hcv.baseTau_eq; have := hcv.baseAz_eq; omega),
        ite_eq_right (by have := hcv.baseAz_eq; omega), ite_eq_right (by omega), ite_eq_left (by
          have := hcv.baseRh_eq; omega),
        show dgc.baseAz + i - dgc.baseAz = i by omega]
    have him : i ∈ dartIdx st.ctx.gdata := List.mem_range.mpr (hcv.nD_eq ▸ hi)
    have hlo := mSatRX_uncondHead st.ctx (f := .inl .azim_lo) (by decide) him
    have hhi := mSatRX_uncondHead st.ctx (f := .inl .azim_hi) (by decide) him
    simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf, lsumR,
      List.map_cons, List.map_nil, add_zero, neg_mul, one_mul,
      Rat.cast_neg, Rat.cast_one, Rat.cast_zero] at hlo hhi
    rw [hdv, Nat.cast_zero]
    exact ⟨by nlinarith, by linarith [hsc.2.2.2.2.2.2.2.2.2.2.1, mul_le_mul_of_nonneg_left hhi
      (le_of_lt hSpos)]⟩
  · intro i hi
    have hdv : denseVal st dgc (dgc.baseRh + i) = st.ctx.P (.inl (.rhazim (dr st.ctx.gdata i))) :=
      by
      unfold denseVal
      rw [ite_eq_right (by have := hcv.baseLn_eq; have := hcv.baseRho_eq; have := hcv.baseYe_eq;
        have := hcv.baseSol_eq; have := hcv.baseTau_eq; have := hcv.baseAz_eq; have :=
        hcv.baseRh_eq; omega),
        ite_eq_right (by have := hcv.baseRho_eq; have := hcv.baseYe_eq; have := hcv.baseSol_eq; have
          := hcv.baseTau_eq; have := hcv.baseAz_eq; have := hcv.baseRh_eq; omega),
        ite_eq_right (by have := hcv.baseYe_eq; have := hcv.baseSol_eq; have := hcv.baseTau_eq; have
          := hcv.baseAz_eq; have := hcv.baseRh_eq; omega),
        ite_eq_right (by have := hcv.baseTau_eq; have := hcv.baseAz_eq; have := hcv.baseRh_eq;
          omega),
        ite_eq_right (by have := hcv.baseAz_eq; have := hcv.baseRh_eq; omega),
        ite_eq_right (by have := hcv.baseRh_eq; omega), ite_eq_right (by omega), ite_eq_left (by
          have := hcv.nVars_eq; omega),
        show dgc.baseRh + i - dgc.baseRh = i by omega]
    have him : i ∈ dartIdx st.ctx.gdata := List.mem_range.mpr (hcv.nD_eq ▸ hi)
    have hlo := mSatRX_uncondHead st.ctx (f := .inl .rhazim_lo) (by decide) him
    have hhi := mSatRX_uncondHead st.ctx (f := .inl .rhazim_hi) (by decide) him
    simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf, lsumR,
      List.map_cons, List.map_nil, add_zero, neg_mul, one_mul,
      Rat.cast_neg, Rat.cast_one, Rat.cast_zero] at hlo hhi
    rw [hdv, Nat.cast_zero]
    exact ⟨by nlinarith, by linarith [hsc.2.2.2.2.2.2.2.2.2.2.2.2.1, mul_le_mul_of_nonneg_left hhi
      (le_of_lt hSpos)]⟩

/-- Full geometric soundness of `autoCloseBounds`:
for ANY `t : PNTree8`, `autoCloseBounds dgc dps p t gp gn` closes every variable residual
against its path-tightened `[lo_j, hi_j]`, yielding
`((gp : ℝ) - (gn : ℝ)) - (10 : ℝ) ^ p * PNTree8.eval dgc.nVars (denseVal st dgc) t ≤ (gp' : ℝ) -
(gn' : ℝ)`! -/
theorem autoCloseBounds_geo_sound {st0 : LpGeoState} {fs : DenseFaceState} {st : LpGeoState}
    (hpv : PathStateValid st0 (toM25PS fs) st)
    {dgc : DenseGraphCache} (hcv : DenseCacheValid st fs dgc)
    {dps : DenseDynState} (hdv : DenseDynValid st dgc dps)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7) (sRowSub : Nat) (t : PNTree8) (gp gn : Nat) :
    let (gp', gn') := autoCloseBounds dgc dps p sRowSub t gp gn
    ((gp : ℝ) - (gn : ℝ)) -
      (10 : ℝ) ^ p * (PNTree8.eval dgc.nVars (denseVal st dgc) t -
        (sRowSub : ℝ) * ((List.range dgc.nE).map (fun j => denseVal st dgc (dgc.baseLn + j))).sum) ≤
      (gp' : ℝ) - (gn' : ℝ) := by
  set S : ℝ := (10 : ℝ) ^ p
  have hnode_b := autoCloseBounds_node_bounds hcv hdv p hp
  have hedge_b := autoCloseBounds_edge_bounds hpv hcv hdv p hp
  obtain ⟨hsol_b, htau_b, haz_b, hrh_b⟩ := autoCloseBounds_face_dart_bounds hcv p hp
  -- Chain all 8 linear sweeps and split `PNTree8.eval` into the 8 ranges!
  unfold autoCloseBounds
  set sBnd := selP p 1000 10000 100000 1000000 10000000
  set c200 := selP p 2000 20000 200000 2000000 20000000
  set c218 := selP p 2180 21800 218000 2180000 21800000
  set c225 := selP p 2250 22500 225000 2250000 22500000
  set c236 := selP p 2360 23600 236000 2360000 23600000
  set c252 := selP p 2520 25200 252000 2520000 25200000
  set c300 := selP p 3000 30000 300000 3000000 30000000
  set s8Lo := selP p 2828 28284 282842 2828427 28284271
  set s8Hi := selP p 2829 28285 282843 2828428 28284272
  set rhoHi := selP p 1176 11755 117548 1175480 11754797
  set piHi := selP p 3142 31416 314160 3141593 31415927
  set fourPiHi := selP p 12567 125664 1256638 12566371 125663707
  set rhazimHi := selP p 3693 36929 369288 3692879 36928783
  set tauHi := selP p 1541 15410 154100 1541000 15410000
  have hel_len : dgc.elems.length = dgc.nE := by rw [hcv.elems_eq, hcv.nE_eq]
  have hec_len : dgc.edgeClasses.length = dgc.nEd := by rw [hcv.edgeClasses_eq, List.length_map,
    hcv.edges_len]
  have hsh0P : t.accP = Nat.shiftRight t.accP (128 * 0) := by simp
  have hsh0N : t.accN = Nat.shiftRight t.accN (128 * 0) := by simp
  have h1 := closeSeqYn_sound t dps c200 c218 c236 c252 S (denseVal st dgc) 0 dgc.elems gp gn
    (fun j hj => (hnode_b j hj).1)
  have h1P : (closeSeqYn dps c200 c218 c236 c252 dgc.elems (Nat.shiftRight t.accP (128 * 0))
    (Nat.shiftRight t.accN (128 * 0)) gp gn).1 =
      Nat.shiftRight t.accP (128 * dgc.baseLn) := by rw [h1.1, Nat.zero_add, hel_len, hcv.baseLn_eq]
  have h1N : (closeSeqYn dps c200 c218 c236 c252 dgc.elems (Nat.shiftRight t.accP (128 * 0))
    (Nat.shiftRight t.accN (128 * 0)) gp gn).2.1 =
      Nat.shiftRight t.accN (128 * dgc.baseLn) := by rw [h1.2.1, Nat.zero_add, hel_len,
        hcv.baseLn_eq]
  rcases hr1 : closeSeqYn dps c200 c218 c236 c252 dgc.elems (Nat.shiftRight t.accP (128 * 0))
    (Nat.shiftRight t.accN (128 * 0)) gp gn with ⟨p1, n1, gp1, gn1⟩
  rw [hr1] at h1 h1P h1N; dsimp only at h1 h1P h1N
  have h2 := closeSeqLn_sound t sBnd sRowSub S (denseVal st dgc) dgc.nE dgc.baseLn gp1 gn1
    (fun j hj => by simpa [S, Nat.zero_add] using (hnode_b j (by omega)).2.1)
  have h2P : (closeSeqLn sBnd sRowSub dgc.nE (Nat.shiftRight t.accP (128 * dgc.baseLn))
    (Nat.shiftRight t.accN (128 * dgc.baseLn)) gp1).1 =
      Nat.shiftRight t.accP (128 * dgc.baseRho) := by rw [h2.1, ← hcv.baseRho_eq]
  have h2N : (closeSeqLn sBnd sRowSub dgc.nE (Nat.shiftRight t.accP (128 * dgc.baseLn))
    (Nat.shiftRight t.accN (128 * dgc.baseLn)) gp1).2.1 =
      Nat.shiftRight t.accN (128 * dgc.baseRho) := by rw [h2.2.1, ← hcv.baseRho_eq]
  rcases hr2 : closeSeqLn sBnd sRowSub dgc.nE (Nat.shiftRight t.accP (128 * dgc.baseLn))
    (Nat.shiftRight t.accN (128 * dgc.baseLn)) gp1 with ⟨p2, n2, gp2⟩
  rw [hr2] at h2 h2P h2N; dsimp only at h2 h2P h2N
  have h3 := closeSeqConst_sound t sBnd rhoHi S (denseVal st dgc) dgc.nE dgc.baseRho gp2 gn1
    (fun j hj => by simpa [Nat.zero_add] using (hnode_b j (by omega)).2.2)
  have h3P : (closeSeqConst sBnd rhoHi dgc.nE (Nat.shiftRight t.accP (128 * dgc.baseRho))
    (Nat.shiftRight t.accN (128 * dgc.baseRho)) gp2 gn1).1 =
      Nat.shiftRight t.accP (128 * dgc.baseYe) := by rw [h3.1, ← hcv.baseYe_eq]
  have h3N : (closeSeqConst sBnd rhoHi dgc.nE (Nat.shiftRight t.accP (128 * dgc.baseRho))
    (Nat.shiftRight t.accN (128 * dgc.baseRho)) gp2 gn1).2.1 =
      Nat.shiftRight t.accN (128 * dgc.baseYe) := by rw [h3.2.1, ← hcv.baseYe_eq]
  rcases hr3 : closeSeqConst sBnd rhoHi dgc.nE (Nat.shiftRight t.accP (128 * dgc.baseRho))
    (Nat.shiftRight t.accN (128 * dgc.baseRho)) gp2 gn1 with ⟨p3, n3, gp3, gn3⟩
  rw [hr3] at h3 h3P h3N; dsimp only at h3 h3P h3N
  have h4 := closeSeqYe_sound t dps c200 c225 c252 c300 s8Lo s8Hi S (denseVal st dgc) dgc.baseYe 0
    dgc.edgeClasses gp3 gn3
    (fun j hj => by simpa [Nat.zero_add] using hedge_b j hj)
  have h4P : (closeSeqYe dps c200 c225 c252 c300 s8Lo s8Hi 0 dgc.edgeClasses (Nat.shiftRight t.accP
    (128 * dgc.baseYe)) (Nat.shiftRight t.accN (128 * dgc.baseYe)) gp3 gn3).1 =
      Nat.shiftRight t.accP (128 * dgc.baseSol) := by rw [h4.1, hec_len, ← hcv.baseSol_eq]
  have h4N : (closeSeqYe dps c200 c225 c252 c300 s8Lo s8Hi 0 dgc.edgeClasses (Nat.shiftRight t.accP
    (128 * dgc.baseYe)) (Nat.shiftRight t.accN (128 * dgc.baseYe)) gp3 gn3).2.1 =
      Nat.shiftRight t.accN (128 * dgc.baseSol) := by rw [h4.2.1, hec_len, ← hcv.baseSol_eq]
  rcases hr4 : closeSeqYe dps c200 c225 c252 c300 s8Lo s8Hi 0 dgc.edgeClasses (Nat.shiftRight t.accP
    (128 * dgc.baseYe)) (Nat.shiftRight t.accN (128 * dgc.baseYe)) gp3 gn3 with ⟨p4, n4, gp4, gn4⟩
  rw [hr4] at h4 h4P h4N; dsimp only at h4 h4P h4N
  have h5 := closeSeqZeroLo_sound t fourPiHi S (denseVal st dgc) dgc.nF dgc.baseSol gp4 gn4
    (fun j hj => by simpa [S] using hsol_b j hj)
  have h5P : (closeSeqZeroLo fourPiHi dgc.nF (Nat.shiftRight t.accP (128 * dgc.baseSol))
    (Nat.shiftRight t.accN (128 * dgc.baseSol)) gp4).1 =
      Nat.shiftRight t.accP (128 * dgc.baseTau) := by rw [h5.1, ← hcv.baseTau_eq]
  have h5N : (closeSeqZeroLo fourPiHi dgc.nF (Nat.shiftRight t.accP (128 * dgc.baseSol))
    (Nat.shiftRight t.accN (128 * dgc.baseSol)) gp4).2.1 =
      Nat.shiftRight t.accN (128 * dgc.baseTau) := by rw [h5.2.1, ← hcv.baseTau_eq]
  rcases hr5 : closeSeqZeroLo fourPiHi dgc.nF (Nat.shiftRight t.accP (128 * dgc.baseSol))
    (Nat.shiftRight t.accN (128 * dgc.baseSol)) gp4 with ⟨p5, n5, gp5⟩
  rw [hr5] at h5 h5P h5N; dsimp only at h5 h5P h5N
  have h6 := closeSeqZeroLo_sound t tauHi S (denseVal st dgc) dgc.nF dgc.baseTau gp5 gn4
    (fun j hj => by simpa [S] using htau_b j hj)
  have h6P : (closeSeqZeroLo tauHi dgc.nF (Nat.shiftRight t.accP (128 * dgc.baseTau))
    (Nat.shiftRight t.accN (128 * dgc.baseTau)) gp5).1 =
      Nat.shiftRight t.accP (128 * dgc.baseAz) := by rw [h6.1, ← hcv.baseAz_eq]
  have h6N : (closeSeqZeroLo tauHi dgc.nF (Nat.shiftRight t.accP (128 * dgc.baseTau))
    (Nat.shiftRight t.accN (128 * dgc.baseTau)) gp5).2.1 =
      Nat.shiftRight t.accN (128 * dgc.baseAz) := by rw [h6.2.1, ← hcv.baseAz_eq]
  rcases hr6 : closeSeqZeroLo tauHi dgc.nF (Nat.shiftRight t.accP (128 * dgc.baseTau))
    (Nat.shiftRight t.accN (128 * dgc.baseTau)) gp5 with ⟨p6, n6, gp6⟩
  rw [hr6] at h6 h6P h6N; dsimp only at h6 h6P h6N
  have h7 := closeSeqZeroLo_sound t piHi S (denseVal st dgc) dgc.nD dgc.baseAz gp6 gn4
    (fun j hj => by simpa [S] using haz_b j hj)
  have h7P : (closeSeqZeroLo piHi dgc.nD (Nat.shiftRight t.accP (128 * dgc.baseAz)) (Nat.shiftRight
    t.accN (128 * dgc.baseAz)) gp6).1 =
      Nat.shiftRight t.accP (128 * dgc.baseRh) := by rw [h7.1, ← hcv.baseRh_eq]
  have h7N : (closeSeqZeroLo piHi dgc.nD (Nat.shiftRight t.accP (128 * dgc.baseAz)) (Nat.shiftRight
    t.accN (128 * dgc.baseAz)) gp6).2.1 =
      Nat.shiftRight t.accN (128 * dgc.baseRh) := by rw [h7.2.1, ← hcv.baseRh_eq]
  rcases hr7 : closeSeqZeroLo piHi dgc.nD (Nat.shiftRight t.accP (128 * dgc.baseAz)) (Nat.shiftRight
    t.accN (128 * dgc.baseAz)) gp6 with ⟨p7, n7, gp7⟩
  rw [hr7] at h7 h7P h7N; dsimp only at h7 h7P h7N
  have h8 := closeSeqZeroLo_sound t rhazimHi S (denseVal st dgc) dgc.nD dgc.baseRh gp7 gn4
    (fun j hj => by simpa [S] using hrh_b j hj)
  rcases hr8 : closeSeqZeroLo rhazimHi dgc.nD (Nat.shiftRight t.accP (128 * dgc.baseRh))
    (Nat.shiftRight t.accN (128 * dgc.baseRh)) gp7 with ⟨p8, n8, gp8⟩
  rw [hr8] at h8; dsimp only at h8
  -- Split `PNTree8.eval dgc.nVars` into the exact 8 sub-ranges!
  set f : Nat → ℝ := fun j => let pr := t.get3 j; ((pr.1 : ℝ) - (pr.2 : ℝ)) * denseVal st dgc j
  have hev_split : PNTree8.eval dgc.nVars (denseVal st dgc) t =
      ((List.range dgc.nE).map (fun j => f (0 + j))).sum +
      ((List.range dgc.nE).map (fun j => f (dgc.baseLn + j))).sum +
      ((List.range dgc.nE).map (fun j => f (dgc.baseRho + j))).sum +
      ((List.range dgc.nEd).map (fun j => f (dgc.baseYe + j))).sum +
      ((List.range dgc.nF).map (fun j => f (dgc.baseSol + j))).sum +
      ((List.range dgc.nF).map (fun j => f (dgc.baseTau + j))).sum +
      ((List.range dgc.nD).map (fun j => f (dgc.baseAz + j))).sum +
      ((List.range dgc.nD).map (fun j => f (dgc.baseRh + j))).sum := by
    unfold PNTree8.eval
    change ((List.range dgc.nVars).map f).sum = _
    rw [hcv.nVars_eq, range_add_sum, hcv.baseRh_eq, range_add_sum, hcv.baseAz_eq, range_add_sum,
        hcv.baseTau_eq, range_add_sum, hcv.baseSol_eq, range_add_sum, hcv.baseYe_eq, range_add_sum,
        hcv.baseRho_eq, range_add_sum, hcv.baseLn_eq]
    simp only [Nat.zero_add]
  rw [hel_len] at h1; rw [hec_len] at h4
  dsimp only
  rw [hsh0P, hsh0N, hr1, h1P, h1N, hr2, h2P, h2N, hr3, h3P, h3N, hr4, h4P, h4N, hr5, h5P, h5N, hr6,
    h6P, h6N, hr7, h7P, h7N, hr8]
  dsimp only [f] at hev_split ⊢
  have h1' := h1.2.2
  have h2' := h2.2.2
  have h3' := h3.2.2
  have h4' := h4.2.2
  have h5' := h5.2.2
  have h6' := h6.2.2
  have h7' := h7.2.2
  have h8' := h8.2.2
  rw [hev_split]
  linarith

end Kepler.Text.LP.DenseCore.Sound
