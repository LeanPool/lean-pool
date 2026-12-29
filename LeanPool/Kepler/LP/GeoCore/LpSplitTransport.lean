/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.GeoCore.LpSplitListComb
public import LeanPool.Kepler.LP.GeoCore.LpGeoSplitFanAzim
public import LeanPool.Kepler.LP.GeoCore.LpGeoSplitFanAddDiag

/-!
# Lp Split Transport

Kepler.Text.LP.GeoCore.LpSplitTransport — Single-step & double-step geometric
  context transport (`lpCondTrans1` / `lpCondTrans2`, exact Lean mirror of HOL
  `lp_cond_trans1`, `lp_ineqs_proofs.vhl:227`) + exhaustive real-order case
  split lemmas (`split4_cases`, `split5_cases`, `split6_cases`, `split218/236/225`),
  lane `hlp-h2a-split-transport-w1`, 2026-12-10 (PURE ADDITION).

  Main results:
  * §1 Exhaustive real-order case splits: `split4_cases` (5-way quad),
    `split5_cases` (11-way pent), `split6_cases` (7-way hex),
    `split218_cases`, `split236_cases`, `split225_cases`.
  * §2 Geometric dictionary connecting `prevEl (findFaceDarts ctx.L d) d` to
    `sigmaFan 0 ctx.V ctx.E (ctx.g d).1 (ctx.g d).2` (`ctx_prevEl_eq_sigma`,
    `ctx_prevEl2_eq_sigma`, `ctx_diag_not_in_listOfDarts`).
  * §3 **`lpCondTrans1`**: transports `ctx : LpGeoCtx` across a single face
    split `(ctx.L, ctx.E) ↦ (u2splitFacesAt ctx.L d, addDiag ctx.V ctx.E (ctx.g d))`
    preserving ALL 14 fields of `LpGeoCtx` (`GoodList`, `GoodListNodesTl`,
    `LpFan`, `hgBij`, `hcomm`, `hbijH`, `hgdec`, `hiff`).
  * §4 Preservation lemmas: `lpCondTrans1_mainSatX` (`MainSatX` invariance via
    `lsumR_perm`), `lpCondTrans1_ye_eq` / `_yn_eq` / `_ln_eq` / `_rho_eq` /
    `_y1_eq` / `_y2_eq` / `_y6_eq`, `lpCondTrans1_estd_sub`, and `lpCondTrans2`
    (double-diagonal pent split).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Text.LP.GeoCore.SplitTransport

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (listPairs listOfDarts findFaceDarts nextEl prevEl eList fList nList GoodList)
open Kepler.Graphs (fgraph)
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.Bridge
open Kepler.Text.LP.GeoCore.SplitFan
open Kepler.Text.LP.GeoCore.SplitListComb

/-! ## §1 Exhaustive real-order case-split lemmas (HOL `split4/5/6_lemma`) -/

/-- Exact Lean mirror of HOL `split4_lemma` (`prove_flyspeck_lp.hl:483-490`):
5-way exhaustive real-order cover for a quad's two diagonals `(a, b)`. -/
theorem split4_cases (a b : ℝ) :
    (a ≤ b ∧ a ≤ sqrt8) ∨
    (b ≤ a ∧ b ≤ sqrt8) ∨
    (a ≤ b ∧ sqrt8 ≤ a ∧ a ≤ 3) ∨
    (b ≤ a ∧ sqrt8 ≤ b ∧ b ≤ 3) ∨
    (3 ≤ a ∧ 3 ≤ b) := by
  rcases le_total a b with hab | hba
  · rcases le_total a sqrt8 with ha8 | h8a
    · exact Or.inl ⟨hab, ha8⟩
    · rcases le_total a 3 with ha3 | h3a
      · exact Or.inr (Or.inr (Or.inl ⟨hab, h8a, ha3⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h3a, le_trans h3a hab⟩)))
  · rcases le_total b sqrt8 with hb8 | h8b
    · exact Or.inr (Or.inl ⟨hba, hb8⟩)
    · rcases le_total b 3 with hb3 | h3b
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hba, h8b, hb3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨le_trans h3b hba, h3b⟩)))

/-- Exact Lean mirror of HOL `split5_lemma` (`prove_flyspeck_lp.hl:493-507`):
11-way exhaustive real-order cover for a pentagon's five diagonals `(a0..a4)`. -/
theorem split5_cases (a0 a1 a2 a3 a4 : ℝ) :
    (sqrt8 ≤ a0 ∧ sqrt8 ≤ a1 ∧ sqrt8 ≤ a2 ∧ sqrt8 ≤ a3 ∧ sqrt8 ≤ a4) ∨
    (a0 ≤ sqrt8 ∧ sqrt8 ≤ a2 ∧ sqrt8 ≤ a3) ∨
    (a1 ≤ sqrt8 ∧ sqrt8 ≤ a3 ∧ sqrt8 ≤ a4) ∨
    (a2 ≤ sqrt8 ∧ sqrt8 ≤ a4 ∧ sqrt8 ≤ a0) ∨
    (a3 ≤ sqrt8 ∧ sqrt8 ≤ a0 ∧ sqrt8 ≤ a1) ∨
    (a4 ≤ sqrt8 ∧ sqrt8 ≤ a1 ∧ sqrt8 ≤ a2) ∨
    (a0 ≤ sqrt8 ∧ a2 ≤ sqrt8) ∨
    (a1 ≤ sqrt8 ∧ a3 ≤ sqrt8) ∨
    (a2 ≤ sqrt8 ∧ a4 ≤ sqrt8) ∨
    (a3 ≤ sqrt8 ∧ a0 ≤ sqrt8) ∨
    (a4 ≤ sqrt8 ∧ a1 ≤ sqrt8) := by
  rcases le_total sqrt8 a0 with h0 | h0
  · rcases le_total sqrt8 a2 with h2 | h2
    · rcases le_total sqrt8 a1 with h1 | h1
      · rcases le_total sqrt8 a3 with h3 | h3
        · rcases le_total sqrt8 a4 with h4 | h4
          · exact Or.inl ⟨h0, h1, h2, h3, h4⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h1, h2⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h0, h1⟩))))
      · rcases le_total sqrt8 a3 with h3 | h3
        · rcases le_total sqrt8 a4 with h4 | h4
          · exact Or.inr (Or.inr (Or.inl ⟨h1, h3, h4⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨h4, h1⟩)))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h3⟩)))))))
    · rcases le_total sqrt8 a4 with h4 | h4
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h4, h0⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2,
        h4⟩))))))))
  · rcases le_total sqrt8 a2 with h2 | h2
    · rcases le_total sqrt8 a3 with h3 | h3
      · exact Or.inr (Or.inl ⟨h0, h2, h3⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3,
        h0⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h2⟩))))))

/-- Exact Lean mirror of HOL `split6_lemma` (`prove_flyspeck_lp.hl:510-518`):
7-way exhaustive real-order cover for a hexagon's six diagonals `(a0..a5)`. -/
theorem split6_cases (a0 a1 a2 a3 a4 a5 : ℝ) :
    (sqrt8 ≤ a0 ∧ sqrt8 ≤ a1 ∧ sqrt8 ≤ a2 ∧ sqrt8 ≤ a3 ∧ sqrt8 ≤ a4 ∧ sqrt8 ≤ a5) ∨
    a0 ≤ sqrt8 ∨ a1 ≤ sqrt8 ∨ a2 ≤ sqrt8 ∨ a3 ≤ sqrt8 ∨ a4 ≤ sqrt8 ∨ a5 ≤ sqrt8 := by
  rcases le_total sqrt8 a0 with h0 | h0
  swap
  · exact Or.inr (Or.inl h0)
  rcases le_total sqrt8 a1 with h1 | h1
  swap
  · exact Or.inr (Or.inr (Or.inl h1))
  rcases le_total sqrt8 a2 with h2 | h2
  swap
  · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
  rcases le_total sqrt8 a3 with h3 | h3
  swap
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  rcases le_total sqrt8 a4 with h4 | h4
  swap
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))))
  rcases le_total sqrt8 a5 with h5 | h5
  swap
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5)))))
  exact Or.inl ⟨h0, h1, h2, h3, h4, h5⟩

theorem split218_cases (y : ℝ) : (109 / 50 : ℝ) ≤ y ∨ y ≤ (109 / 50 : ℝ) := le_total _ _
theorem split236_cases (y : ℝ) : y ≤ (59 / 25 : ℝ) ∨ (59 / 25 : ℝ) ≤ y := le_total _ _
theorem split225_cases (y : ℝ) : (9 / 4 : ℝ) ≤ y ∨ y ≤ (9 / 4 : ℝ) := le_total _ _

/-! ## §2 Geometric dictionary for `prevEl` and `sigmaFan` under `LpGeoCtx` -/

/-- The fan face of `ctx.g d` has cardinality equal to `(findFaceDarts ctx.L d).length`. -/
theorem ctx_face_ncard_eq (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L) :
    ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g d)).ncard =
      (findFaceDarts ctx.L d).length := by
  rw [← ctx.face_image_eq hd, ctx.list_face_eq_findFaceDarts hd]
  have hsub : {x : ℕ × ℕ | x ∈ findFaceDarts ctx.L d} ⊆
      (↑(hypermapOfList ctx.L ctx.hL).darts : Set (ℕ × ℕ)) := by
    intro x hx
    rw [darts_hypermapOfList]
    have hx' : x ∈ findFaceDarts ctx.L d := hx
    exact (dart_in_face ctx.L x).mp (by
      have hff := Kepler.Text.TameLp.findFaceDarts_congr_of_mem ctx.hL.1 hd hx'
      rwa [hff])
  have hinj : Set.InjOn ctx.g {x : ℕ × ℕ | x ∈ findFaceDarts ctx.L d} :=
    ctx.hgBij.injOn.mono hsub
  rw [Set.InjOn.ncard_image hinj]
  have hnod : (findFaceDarts ctx.L d).Nodup := by
    obtain ⟨L₁, f, L₂, hLeq, -, -, hfind⟩ := split_at_first_face hd
    rw [hfind]
    have hnod := ctx.hL.1
    rw [hLeq] at hnod
    unfold listOfDarts at hnod
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons] at hnod
    exact ((List.nodup_append.mp hnod).2.1 |> List.nodup_append.mp).1
  have hcoe : {x : ℕ × ℕ | x ∈ findFaceDarts ctx.L d} =
      (↑(findFaceDarts ctx.L d).toFinset : Set (ℕ × ℕ)) := by
    ext x; simp
  rw [hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnod]

/-- In a fan, `faceMap (σ_v w, v) = (v, w)` for any `dart1OfFan` dart `(v, w)`. -/
theorem fan_faceMap_sigma {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) {v w : V3} (hd : (v, w)
  ∈ dart1OfFan V E) :
    (hypermapOfFanTl V E hfan).faceMap (sigmaFan 0 V E v w, v) = (v, w) := by
  set w1 := sigmaFan 0 V E v w with hw1
  have hvw1E : ({v, w1} : Set V3) ∈ E :=
    (properties_of_setOfEdge_fan 0 V E v w1 hfan).mpr
      (sigma_fan_in_setOfEdge hfan ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd))
  have hw1v1 : (w1, v) ∈ dart1OfFan V E := by
    change ({w1, v} : Set V3) ∈ E; rwa [Set.pair_comm]
  have hinv : inverseSigmaFan 0 V E v w1 = w := by
    rw [← inverse_sigma_fan_eq_inverse1 (v := v) (w := w1) hfan hvw1E]
    exact (INVERSE1_SIGMA_FAN (v := v) hfan).2.2 w hd
  rw [faceMapTl_apply hw1v1]
  unfold fFanPair
  rw [hinv]

/-- `ctx.g (prevEl (findFaceDarts ctx.L d) d) = (sigmaFan 0 V E (ctx.g d).1 (ctx.g d).2, (ctx.g
d).1)`. -/
theorem ctx_g_prevEl_eq_sigma (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L) :
    ctx.g (prevEl (findFaceDarts ctx.L d) d) =
      (sigmaFan 0 ctx.V ctx.E (ctx.g d).1 (ctx.g d).2, (ctx.g d).1) := by
  set p := prevEl (findFaceDarts ctx.L d) d with hp
  have hp_mem : p ∈ listOfDarts ctx.L := by
    have h1 : p ∈ findFaceDarts ctx.L d := prevEl_mem_of_mem ((dart_in_face ctx.L d).mpr hd)
    obtain ⟨L₁, f, L₂, hLeq, hdf, -, hfind⟩ := split_at_first_face hd
    rw [hfind] at h1
    rw [hLeq]; unfold listOfDarts
    exact List.mem_flatten.mpr ⟨listPairs f, List.mem_map.mpr ⟨f, by simp, rfl⟩, h1⟩
  have hfp : (hypermapOfList ctx.L ctx.hL).faceMap p = d := by
    rw [faceMap_hypermapOfList ctx.L ctx.hL (List.mem_toFinset.mpr hp_mem)]
    unfold fList
    have hff : findFaceDarts ctx.L p = findFaceDarts ctx.L d := by
      obtain ⟨L₁, f, L₂, hLeq, hdf, -, hfind⟩ := split_at_first_face hd
      have hp_in_f : p ∈ listPairs f := by
        rw [hp, hfind]; exact prevEl_mem_of_mem hdf
      rw [hfind, findFaceDarts_eq_of_mem ctx.hL.1 (by rw [hLeq]; simp) hp_in_f]
    rw [hff]
    -- `nextEl s (prevEl s d) = d` for `Nodup` list `s` with `d ∈ s`
    exact Kepler.Text.TameLp.nextEl_prevEl
      (by
        obtain ⟨L₁, f, L₂, hLeq, -, -, hfind⟩ := split_at_first_face hd
        rw [hfind]
        have hnod := ctx.hL.1; rw [hLeq] at hnod; unfold listOfDarts at hnod
        simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons] at hnod
        exact ((List.nodup_append.mp hnod).2.1 |> List.nodup_append.mp).1)
      ((dart_in_face ctx.L d).mpr hd)
  have hcomm_p := (ctx.hcomm p (List.mem_toFinset.mpr hp_mem)).2.2
  rw [hfp] at hcomm_p
  have hfan_eq := fan_faceMap_sigma ctx.hfan (ctx.g_mem_dart1 hd)
  exact (hypermapOfFanTl ctx.V ctx.E ctx.hfan).faceMap.injective (hcomm_p.trans hfan_eq.symm)

/-- `ctx.h (prevEl (findFaceDarts ctx.L d) d).1 = sigmaFan 0 ctx.V ctx.E (ctx.g d).1 (ctx.g d).2`.
-/
theorem ctx_h_w1_eq_sigma (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L) :
    ctx.h (prevEl (findFaceDarts ctx.L d) d).1 =
      sigmaFan 0 ctx.V ctx.E (ctx.g d).1 (ctx.g d).2 := by
  have h := congrArg Prod.fst (ctx_g_prevEl_eq_sigma ctx hd)
  rwa [ctx.hgdec] at h

/-- Second predecessor `d_prev2 = prevEl (findFaceDarts L d) (w1, d.1)` maps under `ctx.g`
to `(sigmaFan 0 V E w1 (ctx.g d).1, w1)`. -/
theorem ctx_g_prevEl2_eq_sigma (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L)
    (h3 : 3 < (findFaceDarts ctx.L d).length) :
    let w1_nat := (prevEl (findFaceDarts ctx.L d) d).1
    let d_prev2 := prevEl (findFaceDarts ctx.L d) (w1_nat, d.1)
    let w1 := sigmaFan 0 ctx.V ctx.E (ctx.g d).1 (ctx.g d).2
    ctx.g d_prev2 = (sigmaFan 0 ctx.V ctx.E w1 (ctx.g d).1, w1) := by
  intro w1_nat d_prev2 w1
  obtain ⟨L₁, f, L₂, w1', u, tail, hLeq, -, hdf, -, hfind, -, hperm_lp, -, -, hprev_d, -, -⟩ :=
    u2splitFacesAt_decomp ctx.hL hd h3
  have hw1_eq : w1_nat = w1' := by change (prevEl (findFaceDarts ctx.L d) d).1 = w1'; rw [hprev_d]
  have hd_prev_eq : (w1_nat, d.1) = prevEl (findFaceDarts ctx.L d) d := by
    rw [hprev_d, hw1_eq]
  have hw1v_mem : (w1_nat, d.1) ∈ listOfDarts ctx.L := by
    have hm : (w1', d.1) ∈ listPairs f :=
      hperm_lp.mem_iff.mp (by rw [listPairs_four_plus]; exact List.mem_cons_self ..)
    rw [hw1_eq, hLeq]; unfold listOfDarts
    exact List.mem_flatten.mpr ⟨listPairs f, List.mem_map.mpr ⟨f, by simp, rfl⟩, hm⟩
  have hff : findFaceDarts ctx.L (w1_nat, d.1) = findFaceDarts ctx.L d := by
    have hm : (w1', d.1) ∈ listPairs f :=
      hperm_lp.mem_iff.mp (by rw [listPairs_four_plus]; exact List.mem_cons_self ..)
    rw [hw1_eq, hfind, findFaceDarts_eq_of_mem ctx.hL.1 (by rw [hLeq]; simp) hm]
  have hres := ctx_g_prevEl_eq_sigma ctx hw1v_mem
  rw [hff] at hres
  have hg_w1v : ctx.g (w1_nat, d.1) = (w1, (ctx.g d).1) := by
    rw [hd_prev_eq]; exact ctx_g_prevEl_eq_sigma ctx hd
  rw [hg_w1v] at hres
  exact hres

/-- The new diagonal dart `(d.2, w1_nat)` is NOT in `listOfDarts ctx.L` and `d.2 ≠ w1_nat`. -/
theorem ctx_diag_not_in_listOfDarts (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L)
    (h3 : 3 < (findFaceDarts ctx.L d).length) :
    let w1_nat := (prevEl (findFaceDarts ctx.L d) d).1
    (d.2, w1_nat) ∉ listOfDarts ctx.L ∧ d.2 ≠ w1_nat := by
  intro w1_nat
  have h3fan : 3 < ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g d)).ncard := by
    rw [ctx_face_ncard_eq ctx hd]; exact h3
  have hd_fan : ctx.g d ∈ dartOfFan ctx.V ctx.E := Or.inr (ctx.g_mem_dart1 hd)
  have hnot_fan : ((ctx.g d).2, sigmaFan 0 ctx.V ctx.E (ctx.g d).1 (ctx.g d).2)
      ∉ dartOfFan ctx.V ctx.E :=
    fs_diag_not_in_dart ctx.hfan ctx.hlpfan.2.1 hd_fan h3fan
  have hw1 : ctx.h w1_nat = sigmaFan 0 ctx.V ctx.E (ctx.g d).1 (ctx.g d).2 :=
    ctx_h_w1_eq_sigma ctx hd
  have hgw : ctx.g (d.2, w1_nat) =
      ((ctx.g d).2, sigmaFan 0 ctx.V ctx.E (ctx.g d).1 (ctx.g d).2) := by
    rw [ctx.hgdec (d.2, w1_nat), hw1, ctx.hgdec d]
  constructor
  · intro hmem
    apply hnot_fan
    rw [← hgw]
    exact Or.inr (ctx.g_mem_dart1 hmem)
  · intro heq
    have hsplit := fan_split_fan_face ctx.hfan ctx.hlpfan.2.1 hd_fan
    have hexpl := face_split_fan_face_explicit ctx.hfan ctx.hlpfan.2.1 hd_fan hsplit.1 h3fan
    have hw1_ne : sigmaFan 0 ctx.V ctx.E (ctx.g d).1 (ctx.g d).2 ≠ (ctx.g d).2 :=
      hexpl.2.2.2.2.2.2.2.1
    apply hw1_ne
    rw [← hw1, ← heq, ctx.hgdec]

/-! ## §3 Single-step geometric context transport `lpCondTrans1` (HOL `lp_cond_trans1`) -/

/-- Edge and face commutation of the dart map force node commutation, because
`edgeMap * nodeMap * faceMap = 1` in both hypermaps. -/
theorem comm_of_edge_face_comm (ctx : LpGeoCtx) {L' : fgraph ℕ} {E' : Set (Set V3)}
    (hL' : GoodList L') (hfan' : FAN 0 ctx.V E')
    (hcomm_ef : ∀ x ∈ (hypermapOfList L' hL').darts,
      (hypermapOfFanTl ctx.V E' hfan').edgeMap (ctx.g x) =
        ctx.g ((hypermapOfList L' hL').edgeMap x) ∧
      (hypermapOfFanTl ctx.V E' hfan').faceMap (ctx.g x) =
        ctx.g ((hypermapOfList L' hL').faceMap x)) :
    ∀ x ∈ (hypermapOfList L' hL').darts,
      (hypermapOfFanTl ctx.V E' hfan').edgeMap (ctx.g x) =
        ctx.g ((hypermapOfList L' hL').edgeMap x) ∧
      (hypermapOfFanTl ctx.V E' hfan').nodeMap (ctx.g x) =
        ctx.g ((hypermapOfList L' hL').nodeMap x) ∧
      (hypermapOfFanTl ctx.V E' hfan').faceMap (ctx.g x) =
        ctx.g ((hypermapOfList L' hL').faceMap x) := by
  intro x hx
  refine ⟨(hcomm_ef x hx).1, ?_, (hcomm_ef x hx).2⟩
  -- Let `y = faceMap⁻¹ x ∈ darts L'`; then `faceMap y = x`, and `e (n x) = y` in both hypermaps!
  set HL := hypermapOfList L' hL'
  set HF := hypermapOfFanTl ctx.V E' hfan'
  set y := HL.faceMap.symm x with hy_def
  have hy_mem : y ∈ HL.darts := by
    by_contra hnot
    have hfix : HL.faceMap y = y := HL.faceMap_permutes y hnot
    have hxy : x = y := (Equiv.apply_symm_apply HL.faceMap x).symm.trans hfix
    exact hnot (hxy ▸ hx)
  have hfy : HL.faceMap y = x := Equiv.apply_symm_apply _ _
  have hny_mem : HL.nodeMap x ∈ HL.darts := by
    by_contra hnot
    have hfix := HL.nodeMap_permutes (HL.nodeMap x) hnot
    have h1 : HL.nodeMap x = x := HL.nodeMap.injective hfix
    exact hnot (h1.symm ▸ hx)
  have hcompL : HL.edgeMap (HL.nodeMap x) = y := by
    have hc := Equiv.Perm.congr_fun HL.comp_eq_one y
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hfy] at hc
    exact hc
  have hcompF : HF.edgeMap (HF.nodeMap (ctx.g x)) = ctx.g y := by
    have hc := Equiv.Perm.congr_fun HF.comp_eq_one (ctx.g y)
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at hc
    rw [(hcomm_ef y hy_mem).2, hfy] at hc
    exact hc
  have he_eq : HF.edgeMap (ctx.g (HL.nodeMap x)) = ctx.g y := by
    rw [(hcomm_ef (HL.nodeMap x) hny_mem).1, hcompL]
  exact HF.edgeMap.injective (hcompF.trans he_eq.symm)

/-- A dart bijection commuting with the hypermap structure transports the node condition
`GoodListNodesTl` from the fan to the list hypermap. -/
theorem goodListNodesTl_of_comm (ctx : LpGeoCtx) {L' : fgraph ℕ} {E' : Set (Set V3)}
    (hL' : GoodList L') (hfan' : FAN 0 ctx.V E')
    (hbijH' : Set.BijOn ctx.h (elementsOfList L') ctx.V)
    (hgBij' : Set.BijOn ctx.g ↑(hypermapOfList L' hL').darts
      ↑(hypermapOfFanTl ctx.V E' hfan').darts)
    (hcomm' : ∀ x ∈ (hypermapOfList L' hL').darts,
      (hypermapOfFanTl ctx.V E' hfan').edgeMap (ctx.g x) =
        ctx.g ((hypermapOfList L' hL').edgeMap x) ∧
      (hypermapOfFanTl ctx.V E' hfan').nodeMap (ctx.g x) =
        ctx.g ((hypermapOfList L' hL').nodeMap x) ∧
      (hypermapOfFanTl ctx.V E' hfan').faceMap (ctx.g x) =
        ctx.g ((hypermapOfList L' hL').faceMap x)) :
    GoodListNodesTl L' hL' := by
  set HL := hypermapOfList L' hL'
  set HF := hypermapOfFanTl ctx.V E' hfan'
  have hnode_img : ∀ a ∈ listOfDarts L',
      ctx.g '' HL.node a = HF.node (ctx.g a) := by
    intro a ha
    have haH : a ∈ HL.darts := List.mem_toFinset.mpr ha
    have hiter : ∀ k : ℕ, HF.nodeMap^[k] (ctx.g a) = ctx.g (HL.nodeMap^[k] a) ∧
        HL.nodeMap^[k] a ∈ HL.darts := by
      intro k
      induction k with
      | zero => exact ⟨rfl, haH⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1,
          (hcomm' _ ih.2).2.1]
        refine ⟨rfl, ?_⟩
        by_contra hnot
        have hfix := HL.nodeMap_permutes _ hnot
        exact hnot ((HL.nodeMap.injective hfix).symm ▸ ih.2)
    ext y
    constructor
    · rintro ⟨z, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, by simpa [Equiv.Perm.coe_pow] using (hiter k).1⟩
    · rintro ⟨k, rfl⟩
      exact ⟨HL.nodeMap^[k] a, ⟨k, by simp [Equiv.Perm.coe_pow]⟩,
        by simpa [Equiv.Perm.coe_pow] using (hiter k).1.symm⟩
  have hnode_eq : ∀ a ∈ listOfDarts L',
      HL.node a = {z | z ∈ listOfDarts L' ∧ z.1 = a.1} := by
    intro a ha
    have hga_d1 : ctx.g a ∈ dart1OfFan ctx.V E' := by
      have h := hgBij'.mapsTo (Finset.mem_coe.mpr (List.mem_toFinset.mpr ha))
      rwa [dartsTl_coe] at h
    have hnf : HF.node (ctx.g a) = {y | y ∈ dart1OfFan ctx.V E' ∧ y.1 = (ctx.g a).1} := by
      rw [nodeTl_eq_image hfan' hga_d1]
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(properties_of_setOfEdge_fan 0 ctx.V E' (ctx.g a).1 w hfan').mpr hw, rfl⟩
      · rintro ⟨hy1, hyfst⟩
        refine ⟨y.2, ?_, Prod.ext hyfst.symm rfl⟩
        have hy1' : ((ctx.g a).1, y.2) ∈ dart1OfFan ctx.V E' := by
          rwa [← hyfst]
        exact (properties_of_setOfEdge_fan 0 ctx.V E' (ctx.g a).1 y.2 hfan').mp hy1'
    ext z
    constructor
    · intro hz
      have hzD : z ∈ HL.darts := by
        obtain ⟨k, rfl⟩ := hz
        have := Kepler.Text.Hypermap.dart_invariant_power_node HL (List.mem_toFinset.mpr ha) k
        exact this
      have hzL : z ∈ listOfDarts L' := List.mem_toFinset.mp hzD
      have hgz : ctx.g z ∈ HF.node (ctx.g a) := by
        rw [← hnode_img a ha]; exact Set.mem_image_of_mem _ hz
      rw [hnf] at hgz
      have hfst : ctx.h z.1 = ctx.h a.1 := by
        have h := hgz.2; rwa [ctx.hgdec, ctx.hgdec] at h
      have hz_el := (Kepler.Text.LP.GeoCore.Cond.listOfDarts_fst_snd_mem_elementsOfList hzL).1
      have ha_el := (Kepler.Text.LP.GeoCore.Cond.listOfDarts_fst_snd_mem_elementsOfList ha).1
      exact ⟨hzL, hbijH'.injOn hz_el ha_el hfst⟩
    · rintro ⟨hzL, hzfst⟩
      have hgz_d1 : ctx.g z ∈ dart1OfFan ctx.V E' := by
        have h := hgBij'.mapsTo (Finset.mem_coe.mpr (List.mem_toFinset.mpr hzL))
        rwa [dartsTl_coe] at h
      have hgz_in : ctx.g z ∈ HF.node (ctx.g a) := by
        rw [hnf]; refine ⟨hgz_d1, ?_⟩
        rw [ctx.hgdec, ctx.hgdec, hzfst]
      rw [← hnode_img a ha] at hgz_in
      obtain ⟨z', hz'n, hgz'⟩ := hgz_in
      have hz'D : z' ∈ HL.darts := by
        obtain ⟨k, rfl⟩ := hz'n
        exact Kepler.Text.Hypermap.dart_invariant_power_node HL (List.mem_toFinset.mpr ha) k
      have heq : z' = z := hgBij'.injOn (Finset.mem_coe.mpr hz'D)
        (Finset.mem_coe.mpr (List.mem_toFinset.mpr hzL)) hgz'
      rwa [← heq]
  unfold GoodListNodesTl
  ext S
  simp only [Hypermap.nodeSet, setOfOrbits, nodesOfListSet, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have haL : a ∈ listOfDarts L' := List.mem_toFinset.mp (Finset.mem_coe.mp ha)
    have ha1 := (Kepler.Text.LP.GeoCore.Cond.listOfDarts_fst_snd_mem_elementsOfList haL).1
    exact ⟨a.1, ha1, (hnode_eq a haL).symm⟩
  · rintro ⟨v, hv, rfl⟩
    -- Every `v ∈ listOfElements L'` appears in some face of `L'`, hence as `a.1` of some dart!
    have hv_flat : v ∈ L'.flatten := List.mem_eraseDups.mp hv
    obtain ⟨f0, hf0, hvf0⟩ := List.mem_flatten.mp hv_flat
    have hlen_f0 : (listPairs f0).length = f0.length := listPairs_length f0
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvf0
    have hj' : j < (listPairs f0).length := by omega
    have ha_in_lp : (listPairs f0)[j] ∈ listPairs f0 := List.getElem_mem hj'
    have ha_fst : (listPairs f0)[j].1 = f0[j] := by
      simp only [listPairs, List.getElem_zip]
    have haL : (listPairs f0)[j] ∈ listOfDarts L' :=
      List.mem_flatten.mpr ⟨listPairs f0, List.mem_map.mpr ⟨f0, hf0, rfl⟩, ha_in_lp⟩
    refine ⟨(listPairs f0)[j], Finset.mem_coe.mpr (List.mem_toFinset.mpr haL), ?_⟩
    change HL.node (listPairs f0)[j] = {d | d ∈ listOfDarts L' ∧ d.1 = f0[j]}
    rw [hnode_eq _ haL, ha_fst]

/-- The dart map of `ctx` stays a bijection after splitting the face of `d` in both the list
hypermap and the fan. -/
theorem lpCondTrans1_bijOn (ctx : LpGeoCtx) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts ctx.L) (h3 : 3 < (findFaceDarts ctx.L d).length)
    (hL' : GoodList (u2splitFacesAt ctx.L d))
    (hfan' : FAN 0 ctx.V (addDiag ctx.V ctx.E (ctx.g d)))
    (hfs' : FullySurrounded ctx.V (addDiag ctx.V ctx.E (ctx.g d)))
    (hbijH' : Set.BijOn ctx.h (elementsOfList (u2splitFacesAt ctx.L d)) ctx.V) :
    Set.BijOn ctx.g ↑(hypermapOfList (u2splitFacesAt ctx.L d) hL').darts
      ↑(hypermapOfFanTl ctx.V (addDiag ctx.V ctx.E (ctx.g d)) hfan').darts := by
  let w1_nat := (prevEl (findFaceDarts ctx.L d) d).1
  let L' := u2splitFacesAt ctx.L d
  let E' := addDiag ctx.V ctx.E (ctx.g d)
  have hd1 : ctx.g d ∈ dart1OfFan ctx.V ctx.E := ctx.g_mem_dart1 hd
  have hd_fan : ctx.g d ∈ dartOfFan ctx.V ctx.E := Or.inr hd1
  have hE'_eq : E' = splitFanEdge ctx.V ctx.E (ctx.g d).1 (ctx.g d).2 := by
    change addDiag ctx.V ctx.E (ctx.g d) = _
    rw [addDiag_of_mem hd1]; rfl
  have hsplit := fan_split_fan_face ctx.hfan ctx.hlpfan.2.1 hd_fan
  have hw1 : ctx.h w1_nat = sigmaFan 0 ctx.V ctx.E (ctx.g d).1 (ctx.g d).2 :=
    ctx_h_w1_eq_sigma ctx hd
  have hperm := u2splitFacesAt_darts_perm ctx.hL hd h3
  have hdart1_E' : dart1OfFan ctx.V E' =
      dart1OfFan ctx.V ctx.E ∪
        ({(sigmaFan 0 ctx.V ctx.E (ctx.g d).1 (ctx.g d).2, (ctx.g d).2),
          ((ctx.g d).2, sigmaFan 0 ctx.V ctx.E (ctx.g d).1 (ctx.g d).2)} : Set (V3 × V3)) := by
    rw [← p22b_fs_dartOfFan_eq hfan' hfs']
    change dartOfFan ctx.V E' = _
    rw [hE'_eq]
    simpa only [splitFanFace_snd] using hsplit.2.1
  change Set.BijOn ctx.g ↑(hypermapOfList L' hL').darts
    ↑(hypermapOfFanTl ctx.V E' hfan').darts
  rw [darts_hypermapOfList, dartsTl_coe, hdart1_E']
  refine ⟨?_, ?_, ?_⟩
  · -- MapsTo
    intro x hx
    have hx' : x ∈ listOfDarts L' := hx
    rw [hperm.mem_iff] at hx'
    rcases List.mem_cons.mp hx' with rfl | hx1
    · right; rw [ctx.hgdec (d.2, w1_nat), hw1, ctx.hgdec d]; simp
    · rcases List.mem_cons.mp hx1 with rfl | hxL
      · right; rw [ctx.hgdec (w1_nat, d.2), hw1, ctx.hgdec d]; simp
      · left; exact ctx.g_mem_dart1 hxL
  · -- InjOn (via `hbijH'.injOn` on both coordinates!)
    intro a ha b hb hab
    have haL : a ∈ listOfDarts L' := ha
    have hbL : b ∈ listOfDarts L' := hb
    have ha_el := Kepler.Text.LP.GeoCore.Cond.listOfDarts_fst_snd_mem_elementsOfList haL
    have hb_el := Kepler.Text.LP.GeoCore.Cond.listOfDarts_fst_snd_mem_elementsOfList hbL
    rw [ctx.hgdec, ctx.hgdec, Prod.mk.injEq] at hab
    exact Prod.ext
      (hbijH'.injOn ha_el.1 hb_el.1 hab.1)
      (hbijH'.injOn ha_el.2 hb_el.2 hab.2)
  · -- SurjOn
    intro y hy
    rcases hy with hyE | hyNew
    · have hyD : y ∈ (↑(hypermapOfFanTl ctx.V ctx.E ctx.hfan).darts : Set (V3 × V3)) := by
        rw [dartsTl_coe]; exact hyE
      obtain ⟨x, hx, hgx⟩ := ctx.hgBij.surjOn hyD
      have hxL : x ∈ listOfDarts ctx.L := by
        rwa [darts_hypermapOfList] at hx
      exact ⟨x, hperm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxL)), hgx⟩
    · rcases Set.mem_insert_iff.mp hyNew with rfl | hy2
      · refine ⟨(w1_nat, d.2), hperm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        ?_⟩
        rw [ctx.hgdec (w1_nat, d.2), hw1, ctx.hgdec d]
      · rw [Set.mem_singleton_iff] at hy2; subst hy2
        refine ⟨(d.2, w1_nat), hperm.mem_iff.mpr (List.mem_cons_self ..), ?_⟩
        rw [ctx.hgdec (d.2, w1_nat), hw1, ctx.hgdec d]

/-- The dart map of `ctx` commutes with the edge and face maps after splitting the face of `d`:
the exact five-case match between `u2splitFacesAt_fList` and `f_split_fan_face`. -/
theorem lpCondTrans1_edge_face_comm (ctx : LpGeoCtx) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts ctx.L) (h3 : 3 < (findFaceDarts ctx.L d).length)
    (hL' : GoodList (u2splitFacesAt ctx.L d))
    (hfan' : FAN 0 ctx.V (addDiag ctx.V ctx.E (ctx.g d)))
    (hgBij' : Set.BijOn ctx.g ↑(hypermapOfList (u2splitFacesAt ctx.L d) hL').darts
      ↑(hypermapOfFanTl ctx.V (addDiag ctx.V ctx.E (ctx.g d)) hfan').darts) :
    ∀ x ∈ (hypermapOfList (u2splitFacesAt ctx.L d) hL').darts,
      (hypermapOfFanTl ctx.V (addDiag ctx.V ctx.E (ctx.g d)) hfan').edgeMap (ctx.g x) =
        ctx.g ((hypermapOfList (u2splitFacesAt ctx.L d) hL').edgeMap x) ∧
      (hypermapOfFanTl ctx.V (addDiag ctx.V ctx.E (ctx.g d)) hfan').faceMap (ctx.g x) =
        ctx.g ((hypermapOfList (u2splitFacesAt ctx.L d) hL').faceMap x) := by
  let w1_nat := (prevEl (findFaceDarts ctx.L d) d).1
  let d_prev2 := prevEl (findFaceDarts ctx.L d) (w1_nat, d.1)
  let L' := u2splitFacesAt ctx.L d
  let E' := addDiag ctx.V ctx.E (ctx.g d)
  have hd1 : ctx.g d ∈ dart1OfFan ctx.V ctx.E := ctx.g_mem_dart1 hd
  have hd_fan : ctx.g d ∈ dartOfFan ctx.V ctx.E := Or.inr hd1
  have hE'_eq : E' = splitFanEdge ctx.V ctx.E (ctx.g d).1 (ctx.g d).2 := by
    change addDiag ctx.V ctx.E (ctx.g d) = _
    rw [addDiag_of_mem hd1]; rfl
  have hdiag_info := ctx_diag_not_in_listOfDarts ctx hd h3
  have hw1 : ctx.h w1_nat = sigmaFan 0 ctx.V ctx.E (ctx.g d).1 (ctx.g d).2 :=
    ctx_h_w1_eq_sigma ctx hd
  have hperm := u2splitFacesAt_darts_perm ctx.hL hd h3
  change ∀ x ∈ (hypermapOfList L' hL').darts,
      (hypermapOfFanTl ctx.V E' hfan').edgeMap (ctx.g x) =
        ctx.g ((hypermapOfList L' hL').edgeMap x) ∧
      (hypermapOfFanTl ctx.V E' hfan').faceMap (ctx.g x) =
        ctx.g ((hypermapOfList L' hL').faceMap x)
  intro x hx
  have hxL' : x ∈ listOfDarts L' := List.mem_toFinset.mp hx
  have hgx_d1 : ctx.g x ∈ dart1OfFan ctx.V E' := by
    have h := hgBij'.mapsTo (Finset.mem_coe.mpr hx)
    rwa [dartsTl_coe] at h
  constructor
  · -- edgeMap
    rw [edgeMap_hypermapOfList L' hL' hx, edgeMapTl_apply hgx_d1]
    unfold eFanPair eList
    rw [ctx.hgdec, ctx.hgdec]
  · -- faceMap: exact 5-case match between `u2splitFacesAt_fList` and `f_split_fan_face`!
    rw [faceMap_hypermapOfList L' hL' hx, faceMapTl_apply hgx_d1]
    have h3fan : 3 < ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g d)).ncard := by
      rw [ctx_face_ncard_eq ctx hd]; exact h3
    have hf_fan := f_split_fan_face ctx.hfan ctx.hlpfan.2.1 hd_fan h3fan
    dsimp only at hf_fan
    have hf_list := u2splitFacesAt_fList ctx.hL hd h3 hdiag_info.1 hdiag_info.2
    dsimp only at hf_list
    have hg_ww1 : ctx.g (d.2, w1_nat) =
        ((ctx.g d).2, sigmaFan 0 ctx.V ctx.E (ctx.g d).1 (ctx.g d).2) := by
      rw [ctx.hgdec (d.2, w1_nat), hw1, ctx.hgdec d]
    have hg_w1w : ctx.g (w1_nat, d.2) =
        (sigmaFan 0 ctx.V ctx.E (ctx.g d).1 (ctx.g d).2, (ctx.g d).2) := by
      rw [ctx.hgdec (w1_nat, d.2), hw1, ctx.hgdec d]
    have hg_w1v : ctx.g (w1_nat, d.1) =
        (sigmaFan 0 ctx.V ctx.E (ctx.g d).1 (ctx.g d).2, (ctx.g d).1) := by
      rw [ctx.hgdec (w1_nat, d.1), hw1, ctx.hgdec d]
    have hg_dp2 : ctx.g d_prev2 =
        (sigmaFan 0 ctx.V ctx.E (sigmaFan 0 ctx.V ctx.E (ctx.g d).1 (ctx.g d).2) (ctx.g d).1,
         sigmaFan 0 ctx.V ctx.E (ctx.g d).1 (ctx.g d).2) :=
      ctx_g_prevEl2_eq_sigma ctx hd h3
    have hE'_rw : fFanPair 0 ctx.V E' (ctx.g x) =
        fFanPair 0 ctx.V (splitFanEdge ctx.V ctx.E (ctx.g d).1 (ctx.g d).2) (ctx.g x) := by
      rw [hE'_eq]
    rw [hE'_rw]
    by_cases h1 : x = d
    · subst h1
      rw [hf_list.1, hg_ww1]
      exact hf_fan.1
    · by_cases h2 : x = (d.2, w1_nat)
      · subst h2
        rw [hf_list.2.1, hg_ww1, hg_w1v]
        exact hf_fan.2.1
      · by_cases h3' : x = (w1_nat, d.2)
        · subst h3'
          rw [hf_list.2.2.1, hg_w1w, hf_fan.2.2.1]
          have hcf := (ctx.hcomm d (List.mem_toFinset.mpr hd)).2.2
          rw [faceMap_hypermapOfList ctx.L ctx.hL (List.mem_toFinset.mpr hd),
            faceMapTl_apply hd1] at hcf
          exact hcf
        · by_cases h4 : x = d_prev2
          · subst h4
            rw [hf_list.2.2.2.1, hg_dp2, hg_w1w]
            exact hf_fan.2.2.2.1
          · -- General case: `x` is an old dart different from the 4 special darts!
            have hxL : x ∈ listOfDarts ctx.L := by
              rw [hperm.mem_iff] at hxL'
              rcases List.mem_cons.mp hxL' with rfl | h_
              · exact absurd rfl h2
              · rcases List.mem_cons.mp h_ with rfl | hL_
                · exact absurd rfl h3'
                · exact hL_
            have hne1 : ctx.g x ≠ ctx.g d := fun heq =>
              h1 (hgBij'.injOn (Finset.mem_coe.mpr hx)
                (Finset.mem_coe.mpr (List.mem_toFinset.mpr
                  (hperm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))))) heq)
            have hne2 : ctx.g x ≠ ((ctx.g d).2, sigmaFan 0 ctx.V ctx.E (ctx.g d).1 (ctx.g d).2) :=
              by
              rw [← hg_ww1]
              exact fun heq => h2 (hgBij'.injOn (Finset.mem_coe.mpr hx)
                (Finset.mem_coe.mpr (List.mem_toFinset.mpr (hperm.mem_iff.mpr (List.mem_cons_self
                  ..)))) heq)
            have hne3 : ctx.g x ≠ (sigmaFan 0 ctx.V ctx.E (ctx.g d).1 (ctx.g d).2, (ctx.g d).2) :=
              by
              rw [← hg_w1w]
              exact fun heq => h3' (hgBij'.injOn (Finset.mem_coe.mpr hx)
                (Finset.mem_coe.mpr (List.mem_toFinset.mpr
                  (hperm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) heq)
            have hdp2_mem_L : d_prev2 ∈ listOfDarts ctx.L := by
              obtain ⟨L₁, f, L₂, w1', u, tail, hLeq, -, -, -, hfind, -, hperm_lp, -, -, hprev_d,
                -, hprev_w1v⟩ :=
                u2splitFacesAt_decomp ctx.hL hd h3
              have hw1_eq : w1_nat = w1' := by
                change (prevEl (findFaceDarts ctx.L d) d).1 = w1'
                rw [hprev_d]
              have hdp2_in_f : d_prev2 ∈ listPairs f := by
                change prevEl (findFaceDarts ctx.L d) (w1_nat, d.1) ∈ listPairs f
                rw [hw1_eq, hfind]
                have hm : (w1', d.1) ∈ listPairs f :=
                  hperm_lp.mem_iff.mp (by rw [listPairs_four_plus]; exact List.mem_cons_self ..)
                exact prevEl_mem_of_mem hm
              rw [hLeq]; unfold listOfDarts
              exact List.mem_flatten.mpr ⟨listPairs f, List.mem_map.mpr ⟨f, by simp, rfl⟩,
                hdp2_in_f⟩
            have hne4 : ctx.g x ≠
                (sigmaFan 0 ctx.V ctx.E (sigmaFan 0 ctx.V ctx.E (ctx.g d).1 (ctx.g d).2) (ctx.g
                    d).1,
                 sigmaFan 0 ctx.V ctx.E (ctx.g d).1 (ctx.g d).2) := by
              rw [← hg_dp2]
              exact fun heq => h4 (hgBij'.injOn (Finset.mem_coe.mpr hx)
                (Finset.mem_coe.mpr (List.mem_toFinset.mpr
                  (hperm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    hdp2_mem_L))))) heq)
            have hgx_dof : ctx.g x ∈ dartOfFan ctx.V (splitFanEdge ctx.V ctx.E (ctx.g d).1 (ctx.g
              d).2) := by
              rw [← hE'_eq]; exact Or.inr hgx_d1
            rw [hf_fan.2.2.2.2 _ hgx_dof hne1 hne2 hne3 hne4,
              hf_list.2.2.2.2 x hxL' h1 h2 h3' h4]
            have hcf := (ctx.hcomm x (List.mem_toFinset.mpr hxL)).2.2
            rw [faceMap_hypermapOfList ctx.L ctx.hL (List.mem_toFinset.mpr hxL),
              faceMapTl_apply (ctx.g_mem_dart1 hxL)] at hcf
            exact hcf

/-- **HOL `lp_cond_trans1` (`lp_ineqs_proofs.vhl:227`)**:
Splitting a face of `ctx : LpGeoCtx` at dart `d ∈ listOfDarts ctx.L` with
`3 < (findFaceDarts ctx.L d).length` yields a valid `LpGeoCtx` on
`(u2splitFacesAt ctx.L d, addDiag ctx.V ctx.E (ctx.g d))` with the SAME `V`, `g`, `h`. -/
noncomputable def lpCondTrans1 (ctx : LpGeoCtx) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts ctx.L) (h3 : 3 < (findFaceDarts ctx.L d).length) : LpGeoCtx :=
  let L' := u2splitFacesAt ctx.L d
  let E' := addDiag ctx.V ctx.E (ctx.g d)
  have hd1 : ctx.g d ∈ dart1OfFan ctx.V ctx.E := ctx.g_mem_dart1 hd
  have hd_fan : ctx.g d ∈ dartOfFan ctx.V ctx.E := Or.inr hd1
  have hE'_eq : E' = splitFanEdge ctx.V ctx.E (ctx.g d).1 (ctx.g d).2 := by
    change addDiag ctx.V ctx.E (ctx.g d) = _
    rw [addDiag_of_mem hd1]; rfl
  have hsplit := fan_split_fan_face ctx.hfan ctx.hlpfan.2.1 hd_fan
  have hfan' : FAN 0 ctx.V E' := by rw [hE'_eq]; exact hsplit.1
  have hfs' : FullySurrounded ctx.V E' := by rw [hE'_eq]; exact hsplit.2.2
  have hdiag_info := ctx_diag_not_in_listOfDarts ctx hd h3
  have hL' : GoodList L' := u2splitFacesAt_goodList ctx.hL hd h3 hdiag_info.1 hdiag_info.2
  have hE_sub : ctx.E ⊆ E' := by
    intro e he; rw [hE'_eq]; exact Set.mem_insert_of_mem _ he
  have hlpfan' : LpFan ctx.V E' :=
    ⟨hfan', hfs',
     fun v w hv hw hvw hne => ctx.hlpfan.2.2.1 v w hv hw hvw (fun h => hne (hE_sub h)),
     ctx.hlpfan.2.2.2.1, ctx.hlpfan.2.2.2.2⟩
  have hels_eq : elementsOfList L' = elementsOfList ctx.L :=
    u2splitFacesAt_elementsOfList_eq ctx.hL hd h3
  have hbijH' : Set.BijOn ctx.h (elementsOfList L') ctx.V := by
    rw [hels_eq]; exact ctx.hbijH
  have hiff' : ∀ x, x ∈ elementsOfList L' ↔ ctx.h x ∈ ctx.V := by
    intro x; rw [hels_eq]; exact ctx.hiff x
  have hgBij' : Set.BijOn ctx.g ↑(hypermapOfList L' hL').darts
      ↑(hypermapOfFanTl ctx.V E' hfan').darts :=
    lpCondTrans1_bijOn ctx hd h3 hL' hfan' hfs' hbijH'
  have hcomm' := comm_of_edge_face_comm ctx hL' hfan'
    (lpCondTrans1_edge_face_comm ctx hd h3 hL' hfan' hgBij')
  have hnodes' : GoodListNodesTl L' hL' :=
    goodListNodesTl_of_comm ctx hL' hfan' hbijH' hgBij' hcomm'
  { V := ctx.V
    E := E'
    hfan := hfan'
    L := L'
    hL := hL'
    hnodes := hnodes'
    g := ctx.g
    h := ctx.h
    hlpfan := hlpfan'
    hgBij := hgBij'
    hcomm := hcomm'
    hbijH := hbijH'
    hgdec := ctx.hgdec
    hiff := hiff' }

/-! ## §4 Invariance & preservation lemmas across `lpCondTrans1` -/

theorem lpCondTrans1_V (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L)
    (h3 : 3 < (findFaceDarts ctx.L d).length) :
    (lpCondTrans1 ctx hd h3).V = ctx.V := rfl

theorem lpCondTrans1_E (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L)
    (h3 : 3 < (findFaceDarts ctx.L d).length) :
    (lpCondTrans1 ctx hd h3).E = addDiag ctx.V ctx.E (ctx.g d) := rfl

theorem lpCondTrans1_L (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L)
    (h3 : 3 < (findFaceDarts ctx.L d).length) :
    (lpCondTrans1 ctx hd h3).L = u2splitFacesAt ctx.L d := rfl

theorem lpCondTrans1_gdata (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L)
    (h3 : 3 < (findFaceDarts ctx.L d).length) :
    (lpCondTrans1 ctx hd h3).gdata = u2splitAt ctx.gdata d := rfl

theorem lpCondTrans1_g (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L)
    (h3 : 3 < (findFaceDarts ctx.L d).length) :
    (lpCondTrans1 ctx hd h3).g = ctx.g := rfl

theorem lpCondTrans1_h (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L)
    (h3 : 3 < (findFaceDarts ctx.L d).length) :
    (lpCondTrans1 ctx hd h3).h = ctx.h := rfl

theorem lpCondTrans1_E_sub (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L)
    (h3 : 3 < (findFaceDarts ctx.L d).length) :
    ctx.E ⊆ (lpCondTrans1 ctx hd h3).E := by
  intro e he
  change e ∈ addDiag ctx.V ctx.E (ctx.g d)
  rw [addDiag_of_mem (ctx.g_mem_dart1 hd)]
  exact Set.mem_insert_of_mem _ he

theorem lpCondTrans1_estd_sub (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L)
    (h3 : 3 < (findFaceDarts ctx.L d).length) (hsub : ESTD ctx.V ⊆ ctx.E) :
    ESTD (lpCondTrans1 ctx hd h3).V ⊆ (lpCondTrans1 ctx hd h3).E :=
  hsub.trans (lpCondTrans1_E_sub ctx hd h3)

/-- Distance/node LP variables (`ye`, `yn`, `ln`, `rho`, `y1`, `y2`, `y6`) are
definitionally invariant under `lpCondTrans1`! -/
theorem lpCondTrans1_ye_eq (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L)
    (h3 : 3 < (findFaceDarts ctx.L d).length) (p : ℕ × ℕ) :
    (lpCondTrans1 ctx hd h3).P (.inl (.ye p)) = ctx.P (.inl (.ye p)) := rfl

theorem lpCondTrans1_yn_eq (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L)
    (h3 : 3 < (findFaceDarts ctx.L d).length) (x : ℕ) :
    (lpCondTrans1 ctx hd h3).P (.inl (.yn x)) = ctx.P (.inl (.yn x)) := rfl

theorem lpCondTrans1_ln_eq (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L)
    (h3 : 3 < (findFaceDarts ctx.L d).length) (x : ℕ) :
    (lpCondTrans1 ctx hd h3).P (.inl (.ln x)) = ctx.P (.inl (.ln x)) := rfl

theorem lpCondTrans1_rho_eq (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L)
    (h3 : 3 < (findFaceDarts ctx.L d).length) (x : ℕ) :
    (lpCondTrans1 ctx hd h3).P (.inl (.rho x)) = ctx.P (.inl (.rho x)) := rfl

theorem lpCondTrans1_y1_eq (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L)
    (h3 : 3 < (findFaceDarts ctx.L d).length) (p : ℕ × ℕ) :
    (lpCondTrans1 ctx hd h3).P (.inl (.y1 p)) = ctx.P (.inl (.y1 p)) := rfl

theorem lpCondTrans1_y2_eq (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L)
    (h3 : 3 < (findFaceDarts ctx.L d).length) (p : ℕ × ℕ) :
    (lpCondTrans1 ctx hd h3).P (.inl (.y2 p)) = ctx.P (.inl (.y2 p)) := rfl

theorem lpCondTrans1_y6_eq (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L)
    (h3 : 3 < (findFaceDarts ctx.L d).length) (p : ℕ × ℕ) :
    (lpCondTrans1 ctx hd h3).P (.inl (.y6 p)) = ctx.P (.inl (.y6 p)) := rfl

/-- **`MainSatX` invariance under `lpCondTrans1`**: because `u2splitFacesAt L d`
preserves `GraphData.elements` up to permutation and `ln` is unchanged, `12 ≤ Σ ln`
transports unconditionally! -/
theorem lpCondTrans1_mainSatX (ctx : LpGeoCtx) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts ctx.L) (h3 : 3 < (findFaceDarts ctx.L d).length)
    (hmain : MainSatX ctx.gdata ctx.P) :
    MainSatX (lpCondTrans1 ctx hd h3).gdata (lpCondTrans1 ctx hd h3).P := by
  have hperm := u2splitFacesAt_elements_perm ctx.hL hd h3
  have heq : lsumR ((lpCondTrans1 ctx hd h3).gdata.elements.map
      (fun x => (lpCondTrans1 ctx hd h3).P (.inl (.ln x)))) =
      lsumR (ctx.gdata.elements.map (fun x => ctx.P (.inl (.ln x)))) :=
    lsumR_perm (hperm.map (fun x => ctx.P (.inl (.ln x))))
  change (12 : ℝ) ≤ lsumR _
  rw [heq]
  exact hmain

/-- Double-step transport `lpCondTrans2` (for pent 2-diagonal children `twos[j]`). -/
noncomputable def lpCondTrans2 (ctx : LpGeoCtx) {d1 d2 : ℕ × ℕ}
    (hd1 : d1 ∈ listOfDarts ctx.L) (h3_1 : 3 < (findFaceDarts ctx.L d1).length)
    (hd2 : d2 ∈ listOfDarts (u2splitFacesAt ctx.L d1))
    (h3_2 : 3 < (findFaceDarts (u2splitFacesAt ctx.L d1) d2).length) : LpGeoCtx :=
  lpCondTrans1 (lpCondTrans1 ctx hd1 h3_1) hd2 h3_2

theorem lpCondTrans2_gdata (ctx : LpGeoCtx) {d1 d2 : ℕ × ℕ}
    (hd1 : d1 ∈ listOfDarts ctx.L) (h3_1 : 3 < (findFaceDarts ctx.L d1).length)
    (hd2 : d2 ∈ listOfDarts (u2splitFacesAt ctx.L d1))
    (h3_2 : 3 < (findFaceDarts (u2splitFacesAt ctx.L d1) d2).length) :
    (lpCondTrans2 ctx hd1 h3_1 hd2 h3_2).gdata = u2splitAt (u2splitAt ctx.gdata d1) d2 := rfl

theorem lpCondTrans2_mainSatX (ctx : LpGeoCtx) {d1 d2 : ℕ × ℕ}
    (hd1 : d1 ∈ listOfDarts ctx.L) (h3_1 : 3 < (findFaceDarts ctx.L d1).length)
    (hd2 : d2 ∈ listOfDarts (u2splitFacesAt ctx.L d1))
    (h3_2 : 3 < (findFaceDarts (u2splitFacesAt ctx.L d1) d2).length)
    (hmain : MainSatX ctx.gdata ctx.P) :
    MainSatX (lpCondTrans2 ctx hd1 h3_1 hd2 h3_2).gdata
      (lpCondTrans2 ctx hd1 h3_1 hd2 h3_2).P :=
  lpCondTrans1_mainSatX _ hd2 h3_2 (lpCondTrans1_mainSatX ctx hd1 h3_1 hmain)


end Kepler.Text.LP.GeoCore.SplitTransport
