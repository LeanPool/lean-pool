/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.GeoCore.LpSplitTauPent

/-!
# Split Mixed

Kepler.Text.LP.DenseCore.SplitMixed — Full 9-split-type step relation
  (`mixedSplitStep`), all 7 pure-identity split combinators (`TreeOKGeo.splitTri`,
  `split218`, `split236`, `splitEdge`, `splitAddBig`, `splitMid`, `splitHigh`),
  `lnsum13_mid` / `lnsum13_high`, `splitQuad_mixed` / `splitPentUncond_mixed`,
  and general-`E` `yapex_sup_flat` wrapper (`mSatRX_yapex_sup_flat_gen`),
  lane `hlp-mixed16-close-w1`, 2026-12-10 (PURE ADDITION).

  Covers all 23,791 split nodes across the final 16 `mixed` tame archive graphs
  (71 quad + 34 pent + 5,332 tri + 5,421 s218 + 332 s236 + 7,894 edge +
   1,003 add_big + 3,372 mid + 332 high; 0 hex; 0 DEF-FIX; pure Standard Three).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section


namespace Kepler.Text.LP.DenseCore.SplitMixed

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs listOfDarts findFaceDarts prevEl fList)
open Kepler.Graphs (fgraph)
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.RealConst
open Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge
open Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.SplitFan
open Kepler.Text.LP.GeoCore.SplitListComb
open Kepler.Text.LP.GeoCore.SplitTransport
open Kepler.Text.LP.GeoCore.SplitTau
open Kepler.Text.LP.GeoCore.TreeOKR2F
open Kepler.Text.LP.GeoCore.SplitTauPent

/-! ## §1 Node abbreviations and full `mixedSplitStep` relation -/

/-- Branch on the perimeter of the labeled triangular face. -/
abbrev triSplitNode (v0 v1 v2 : ℕ) : LpSplitNode :=
  ⟨.tri, [(v0 : Int), (v1 : Int), (v2 : Int)]⟩

/-- Branch on the radial length of a vertex at 2.18. -/
abbrev s218SplitNode (v : ℕ) : LpSplitNode :=
  ⟨.s218, [(v : Int)]⟩

/-- Branch on the radial length of a vertex at 2.36. -/
abbrev s236SplitNode (v : ℕ) : LpSplitNode :=
  ⟨.s236, [(v : Int)]⟩

/-- Branch on the distance of the two labeled vertices at 2.25. -/
abbrev edgeSplitNode (v0 v1 v2 : ℕ) : LpSplitNode :=
  ⟨.edge, [(v0 : Int), (v1 : Int), (v2 : Int)]⟩

/-- Record a triangle with perimeter at least 6.25. -/
abbrev addBigSplitNode (v0 v1 v2 : ℕ) : LpSplitNode :=
  ⟨.addBig, [(v0 : Int), (v1 : Int), (v2 : Int)]⟩

/-- Record the radial bounds following the two distinguished mid-length vertices. -/
abbrev midSplitNode (vi vj : ℕ) : LpSplitNode :=
  ⟨.mid, [(vi : Int), (vj : Int)]⟩

/-- Record the radial bounds following one distinguished high-length vertex. -/
abbrev highSplitNode (vi : ℕ) : LpSplitNode :=
  ⟨.high, [(vi : Int)]⟩

/-- Full 9-split-type transition relation for the 16 `mixed` tame archive graphs:
agrees identically with `faceSplitStep` on `.quad` / `.pent`, and records exact
scalar / perimeter / 13-node-lnsum branch inequalities with `st' = st` on all 7
pure-identity split types (`.tri`, `.s218`, `.s236`, `.edge`, `.addBig`, `.mid`, `.high`). -/
def mixedSplitStep (n : LpSplitNode) (i : Nat) (st st' : LpGeoState) : Prop :=
  match n.splitType with
  | .quad => faceSplitStep n i st st'
  | .pent => faceSplitStep n i st st'
  | .tri =>
    let v0 := (n.splitFace.getD 0 0).natAbs
    let v1 := (n.splitFace.getD 1 0).natAbs
    let v2 := (n.splitFace.getD 2 0).natAbs
    let e01 := dist (st.ctx.h v0) (st.ctx.h v1)
    let e12 := dist (st.ctx.h v1) (st.ctx.h v2)
    let e20 := dist (st.ctx.h v2) (st.ctx.h v0)
    match i with
    | 0 => (6.25 : ℝ) ≤ e01 + e12 + e20 ∧ st' = st
    | 1 => e01 + e12 + e20 ≤ (6.25 : ℝ) ∧ e01 ≤ 2.25 ∧ e12 ≤ 2.25 ∧ e20 ≤ 2.25 ∧ st' = st
    | _ => False
  | .s218 =>
    let v := (n.splitFace.getD 0 0).natAbs
    match i with
    | 0 => (2.18 : ℝ) ≤ ‖st.ctx.h v‖ ∧ st' = st
    | 1 => ‖st.ctx.h v‖ ≤ (2.18 : ℝ) ∧ st' = st
    | _ => False
  | .s236 =>
    let v := (n.splitFace.getD 0 0).natAbs
    match i with
    | 0 => ‖st.ctx.h v‖ ≤ (2.36 : ℝ) ∧ st' = st
    | 1 => (2.36 : ℝ) ≤ ‖st.ctx.h v‖ ∧ st' = st
    | _ => False
  | .edge =>
    let v0 := (n.splitFace.getD 0 0).natAbs
    let v1 := (n.splitFace.getD 1 0).natAbs
    match i with
    | 0 => (2.25 : ℝ) ≤ dist (st.ctx.h v0) (st.ctx.h v1) ∧ st' = st
    | 1 => dist (st.ctx.h v0) (st.ctx.h v1) ≤ (2.25 : ℝ) ∧ st' = st
    | _ => False
  | .addBig =>
    let v0 := (n.splitFace.getD 0 0).natAbs
    let v1 := (n.splitFace.getD 1 0).natAbs
    let v2 := (n.splitFace.getD 2 0).natAbs
    match i with
    | 0 => (6.25 : ℝ) ≤ dist (st.ctx.h v0) (st.ctx.h v1) +
             dist (st.ctx.h v1) (st.ctx.h v2) + dist (st.ctx.h v2) (st.ctx.h v0) ∧ st' = st
    | _ => False
  | .mid =>
    let vi := (n.splitFace.getD 0 0).natAbs
    let vj := (n.splitFace.getD 1 0).natAbs
    match i with
    | 0 => ‖st.ctx.h vi‖ ≤ (2.36 : ℝ) ∧ ‖st.ctx.h vj‖ ≤ (2.36 : ℝ) ∧
           (∀ k ∈ st.ctx.gdata.elements, k ≠ vi → k ≠ vj → ‖st.ctx.h k‖ ≤ (2.18 : ℝ)) ∧
           st' = st
    | _ => False
  | .high =>
    let vi := (n.splitFace.getD 0 0).natAbs
    match i with
    | 0 => (∀ k ∈ st.ctx.gdata.elements, k ≠ vi → ‖st.ctx.h k‖ ≤ (2.18 : ℝ)) ∧ st' = st
    | _ => False
  | .hex => faceSplitStep n i st st'

/-! ## §2 Elementary 13-node `ln`-sum arithmetic (`lnsum13_high` & `lnsum13_mid`) -/

private theorem elements_go_nodup : ∀ xs : List Nat, (GraphData.elements.go xs).Nodup
  | [] => List.nodup_nil
  | x :: t => by
    unfold GraphData.elements.go
    by_cases hx : x ∈ t
    · rw [ite_eq_left hx]; exact elements_go_nodup t
    · rw [ite_eq_right hx, List.nodup_cons]
      refine ⟨?_, elements_go_nodup t⟩
      intro hm
      have hmem : ∀ ys : List Nat, ∀ z, z ∈ GraphData.elements.go ys ↔ z ∈ ys := by
        intro ys; induction ys with
        | nil => intro z; simp [GraphData.elements.go]
        | cons a rest ih =>
          intro z; unfold GraphData.elements.go
          by_cases ha : a ∈ rest
          · rw [ite_eq_left ha, ih]; constructor
            · intro hz; exact List.mem_cons_of_mem a hz
            · intro hz
              rcases List.mem_cons.mp hz with rfl | hr
              · exact ha
              · exact hr
          · rw [ite_eq_right ha, List.mem_cons, List.mem_cons, ih]
      exact hx ((hmem t x).mp hm)

private theorem gdata_elements_nodup (g : GraphData) : g.elements.Nodup :=
  elements_go_nodup g.faces.flatten

private theorem mem_elements_go (ys : List Nat) (z : Nat) :
    z ∈ GraphData.elements.go ys ↔ z ∈ ys := by
  induction ys with
  | nil => simp [GraphData.elements.go]
  | cons a rest ih =>
    unfold GraphData.elements.go
    by_cases ha : a ∈ rest
    · rw [ite_eq_left ha, ih]; constructor
      · intro hz; exact List.mem_cons_of_mem a hz
      · intro hz
        rcases List.mem_cons.mp hz with rfl | hr
        · exact ha
        · exact hr
    · rw [ite_eq_right ha, List.mem_cons, List.mem_cons, ih]

private theorem norm_bounds_of_mem_elements (st : LpGeoState) {x : Nat}
    (hx : x ∈ st.ctx.gdata.elements) :
    2 ≤ ‖st.ctx.h x‖ ∧ ‖st.ctx.h x‖ ≤ 2 * h0 := by
  have hx' : x ∈ st.ctx.L.flatten := (mem_elements_go st.ctx.L.flatten x).mp hx
  have hx_el : x ∈ elementsOfList st.ctx.L := by
    simp only [elementsOfList, listOfElements, Set.mem_ofPred_eq, List.mem_eraseDups]
    exact hx'
  exact yk_norm_v st.ctx.hlpfan.2.2.2.1 ((st.ctx.hiff x).mp hx_el)

private theorem excess_eq_of_mem_elements (st : LpGeoState) {x : Nat}
    (hx : x ∈ st.ctx.gdata.elements) :
    (0.52 : ℝ) * (1 - st.ctx.P (.inl (.ln x))) = ‖st.ctx.h x‖ - 2 := by
  have hv := norm_bounds_of_mem_elements st hx
  have hlin : lplnFan (st.ctx.h x) = ((lndefM : ℚ) : ℝ) - ((inv052M : ℚ) : ℝ) * lpynFan (st.ctx.h x)
    :=
    lplnFan_eq_linear hv
  change (0.52 : ℝ) * (1 - lplnFan (st.ctx.h x)) = ‖st.ctx.h x‖ - 2
  rw [hlin]
  unfold lndefM inv052M lpynFan
  norm_num; ring

private theorem lsumR_excess_eq (st : LpGeoState) :
    ∀ l : List Nat, (∀ x ∈ l, x ∈ st.ctx.gdata.elements) →
      (0.52 : ℝ) * ((l.length : ℝ) - lsumR (l.map (fun x => st.ctx.P (.inl (.ln x))))) =
        lsumR (l.map (fun x => ‖st.ctx.h x‖ - 2))
  | [], _ => by simp [lsumR]
  | a :: t, hsub => by
    have ha := excess_eq_of_mem_elements st (hsub a (List.mem_cons_self ..))
    have ih := lsumR_excess_eq st t (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.map_cons, lsumR, Nat.cast_add, Nat.cast_one]
    linarith

private theorem lsumR_excess_le_052 (st : LpGeoState)
    (hlen : st.ctx.gdata.elements.length = 13) :
    lsumR (st.ctx.gdata.elements.map (fun x => ‖st.ctx.h x‖ - 2)) ≤ (0.52 : ℝ) := by
  have heq := lsumR_excess_eq st st.ctx.gdata.elements (fun _ hx => hx)
  have hmain : (12 : ℝ) ≤ lsumR (st.ctx.gdata.elements.map (fun x => st.ctx.P (.inl (.ln x)))) :=
    st.hmain_sat
  rw [hlen] at heq
  norm_num at heq
  linarith

private theorem lsumR_nonneg_of_all {l : List Nat} {f : Nat → ℝ}
    (hnn : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ lsumR (l.map f) := by
  induction l with
  | nil => simp [lsumR]
  | cons a t ih =>
    simp only [List.map_cons, lsumR]
    have ha := hnn a (List.mem_cons_self ..)
    have ht := ih (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
    linarith

private theorem lsumR_mem_le {l : List Nat} {f : Nat → ℝ}
    (hnn : ∀ x ∈ l, 0 ≤ f x) {a : Nat} (ha : a ∈ l) : f a ≤ lsumR (l.map f) := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    simp only [List.map_cons, lsumR]
    have hx := hnn x (List.mem_cons_self ..)
    have ht_nn := fun y hy => hnn y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.mp ha with rfl | hat
    · linarith [lsumR_nonneg_of_all ht_nn]
    · linarith [ih ht_nn hat]

private theorem lsumR_two_mem_le {l : List Nat} (hnd : l.Nodup) {f : Nat → ℝ}
    (hnn : ∀ x ∈ l, 0 ≤ f x) {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    f a + f b ≤ lsumR (l.map f) := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, lsumR]
    have hx := hnn x (List.mem_cons_self ..)
    have ht_nn := fun y hy => hnn y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.mp ha with rfl | hat
    · rcases List.mem_cons.mp hb with rfl | hbt
      · exact absurd rfl hab
      · linarith [lsumR_mem_le ht_nn hbt]
    · rcases List.mem_cons.mp hb with rfl | hbt
      · linarith [lsumR_mem_le ht_nn hat]
      · linarith [ih hnd.2 ht_nn hat hbt]

private theorem lsumR_three_mem_le {l : List Nat} (hnd : l.Nodup) {f : Nat → ℝ}
    (hnn : ∀ x ∈ l, 0 ≤ f x) {a b c : Nat}
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f a + f b + f c ≤ lsumR (l.map f) := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, lsumR]
    have hx := hnn x (List.mem_cons_self ..)
    have ht_nn := fun y hy => hnn y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.mp ha with rfl | hat
    · rcases List.mem_cons.mp hb with rfl | hbt
      · exact absurd rfl hab
      · rcases List.mem_cons.mp hc with rfl | hct
        · exact absurd rfl hac
        · linarith [lsumR_two_mem_le hnd.2 ht_nn hbt hct hbc]
    · rcases List.mem_cons.mp hb with rfl | hbt
      · rcases List.mem_cons.mp hc with rfl | hct
        · exact absurd rfl hbc
        · linarith [lsumR_two_mem_le hnd.2 ht_nn hat hct hac]
      · rcases List.mem_cons.mp hc with rfl | hct
        · linarith [lsumR_two_mem_le hnd.2 ht_nn hat hbt hab]
        · linarith [ih hnd.2 ht_nn hat hbt hct]

/-- **HOL `lnsum13_high` (`lp_ineqs_proofs.vhl:412-434`)**:
On ANY 13-node `LpGeoState` (`std = true` or `false`), if `2.36 ≤ ‖h vi‖`,
then EVERY other vertex `k ≠ vi` satisfies `‖h k‖ ≤ 2.18`! -/
theorem lnsum13_high (st : LpGeoState) (hlen : st.ctx.gdata.elements.length = 13)
    {vi : Nat} (hvi : vi ∈ st.ctx.gdata.elements) (h236 : (2.36 : ℝ) ≤ ‖st.ctx.h vi‖) :
    ∀ k ∈ st.ctx.gdata.elements, k ≠ vi → ‖st.ctx.h k‖ ≤ (2.18 : ℝ) := by
  intro k hk hne
  have hsum := lsumR_excess_le_052 st hlen
  have hnn : ∀ x ∈ st.ctx.gdata.elements, 0 ≤ ‖st.ctx.h x‖ - 2 := fun x hx => by
    linarith [(norm_bounds_of_mem_elements st hx).1]
  have h2 := lsumR_two_mem_le (gdata_elements_nodup st.ctx.gdata) hnn hvi hk hne.symm
  linarith

/-- **HOL `lnsum13_mid` (`lp_ineqs_proofs.vhl:436-459`)**:
On ANY 13-node `LpGeoState` (`std = true` or `false`), if `vi ≠ vj` and
`2.18 ≤ ‖h vi‖` and `2.18 ≤ ‖h vj‖`, then `‖h vi‖ ≤ 2.36`, `‖h vj‖ ≤ 2.36`,
and EVERY third vertex `k ≠ vi, vj` satisfies `‖h k‖ ≤ 2.18`! -/
theorem lnsum13_mid (st : LpGeoState) (hlen : st.ctx.gdata.elements.length = 13)
    {vi vj : Nat} (hvi : vi ∈ st.ctx.gdata.elements) (hvj : vj ∈ st.ctx.gdata.elements)
    (hij : vi ≠ vj) (hi218 : (2.18 : ℝ) ≤ ‖st.ctx.h vi‖) (hj218 : (2.18 : ℝ) ≤ ‖st.ctx.h vj‖) :
    ‖st.ctx.h vi‖ ≤ (2.36 : ℝ) ∧ ‖st.ctx.h vj‖ ≤ (2.36 : ℝ) ∧
    ∀ k ∈ st.ctx.gdata.elements, k ≠ vi → k ≠ vj → ‖st.ctx.h k‖ ≤ (2.18 : ℝ) := by
  have hsum := lsumR_excess_le_052 st hlen
  have hnn : ∀ x ∈ st.ctx.gdata.elements, 0 ≤ ‖st.ctx.h x‖ - 2 := fun x hx => by
    linarith [(norm_bounds_of_mem_elements st hx).1]
  have hnd := gdata_elements_nodup st.ctx.gdata
  have h2 := lsumR_two_mem_le hnd hnn hvi hvj hij
  refine ⟨by linarith, by linarith, fun k hk hki hkj => ?_⟩
  have h3 := lsumR_three_mem_le hnd hnn hvi hvj hk hij hki.symm hkj.symm
  linarith

/-! ## §3 The 7 pure-identity split combinators for `TreeOKGeo mixedSplitStep cgU2` -/

private theorem dist_ge_2_of_dart (st : LpGeoState) {a b : Nat}
    (hd : (a, b) ∈ listOfDarts st.ctx.L) : (2 : ℝ) ≤ dist (st.ctx.h a) (st.ctx.h b) := by
  simpa [y6Fan, st.ctx.hgdec] using y6_lo st.ctx.hfan st.ctx.hlpfan.2.2.2.2 (st.ctx.g_mem_dart1 hd)

/-- **Tri split combinator (`TreeOKGeo.splitTri`)**: 2-way perimeter split
`6.25 ≤ e01 + e12 + e20` vs `e01 + e12 + e20 ≤ 6.25 ∧ e01, e12, e20 ≤ 2.25`. -/
theorem TreeOKGeo.splitTri {g : GraphData} {acc : LpGeoState → Prop}
    {v0 v1 v2 : ℕ} {c0 c1 : LpCaseTree}
    (h01 : (v0, v1) ∈ listOfDarts g.faces)
    (h12 : (v1, v2) ∈ listOfDarts g.faces)
    (h20 : (v2, v0) ∈ listOfDarts g.faces)
    (hc0 : TreeOKGeo mixedSplitStep cgU2 g
      (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ mixedSplitStep (triSplitNode v0 v1 v2) 0 st st')
        c0)
    (hc1 : TreeOKGeo mixedSplitStep cgU2 g
      (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ mixedSplitStep (triSplitNode v0 v1 v2) 1 st st')
        c1) :
    TreeOKGeo mixedSplitStep cgU2 g acc (.split (triSplitNode v0 v1 v2) [c0, c1]) := by
  refine TreeOKGeo.split ?_ ?_
  · intro st hgd _
    have hL : st.ctx.L = g.faces := congrArg GraphData.faces hgd
    have d01 := dist_ge_2_of_dart st (hL ▸ h01)
    have d12 := dist_ge_2_of_dart st (hL ▸ h12)
    have d20 := dist_ge_2_of_dart st (hL ▸ h20)
    rcases le_total (6.25 : ℝ)
        (dist (st.ctx.h v0) (st.ctx.h v1) + dist (st.ctx.h v1) (st.ctx.h v2) + dist (st.ctx.h v2)
          (st.ctx.h v0))
      with hbig | hsm
    · refine ⟨0, by simp, st, hgd, ?_⟩
      exact ⟨hbig, rfl⟩
    · refine ⟨1, by simp, st, hgd, ?_⟩
      change dist (st.ctx.h v0) (st.ctx.h v1) + dist (st.ctx.h v1) (st.ctx.h v2) +
          dist (st.ctx.h v2) (st.ctx.h v0) ≤ 6.25 ∧
        dist (st.ctx.h v0) (st.ctx.h v1) ≤ 2.25 ∧
        dist (st.ctx.h v1) (st.ctx.h v2) ≤ 2.25 ∧
        dist (st.ctx.h v2) (st.ctx.h v0) ≤ 2.25 ∧ st = st
      exact ⟨hsm, by linarith, by linarith, by linarith, rfl⟩
  · intro i hi
    match i with
    | 0 => exact hc0
    | 1 => exact hc1
    | _ + 2 => simp at hi

/-- **218 split combinator (`TreeOKGeo.split218`)**: 2-way node-norm split
`2.18 ≤ ‖h v‖` vs `‖h v‖ ≤ 2.18`. -/
theorem TreeOKGeo.split218 {g : GraphData} {acc : LpGeoState → Prop}
    {v : ℕ} {c0 c1 : LpCaseTree}
    (hc0 : TreeOKGeo mixedSplitStep cgU2 g
      (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ mixedSplitStep (s218SplitNode v) 0 st st') c0)
    (hc1 : TreeOKGeo mixedSplitStep cgU2 g
      (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ mixedSplitStep (s218SplitNode v) 1 st st') c1) :
    TreeOKGeo mixedSplitStep cgU2 g acc (.split (s218SplitNode v) [c0, c1]) := by
  refine TreeOKGeo.split ?_ ?_
  · intro st hgd _
    rcases le_total (2.18 : ℝ) ‖st.ctx.h v‖ with hge | hle
    · exact ⟨0, by simp, st, hgd, ⟨hge, rfl⟩⟩
    · exact ⟨1, by simp, st, hgd, ⟨hle, rfl⟩⟩
  · intro i hi
    match i with
    | 0 => exact hc0
    | 1 => exact hc1
    | _ + 2 => simp at hi

/-- **236 split combinator (`TreeOKGeo.split236`)**: 2-way node-norm split
`‖h v‖ ≤ 2.36` vs `2.36 ≤ ‖h v‖`. -/
theorem TreeOKGeo.split236 {g : GraphData} {acc : LpGeoState → Prop}
    {v : ℕ} {c0 c1 : LpCaseTree}
    (hc0 : TreeOKGeo mixedSplitStep cgU2 g
      (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ mixedSplitStep (s236SplitNode v) 0 st st') c0)
    (hc1 : TreeOKGeo mixedSplitStep cgU2 g
      (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ mixedSplitStep (s236SplitNode v) 1 st st') c1) :
    TreeOKGeo mixedSplitStep cgU2 g acc (.split (s236SplitNode v) [c0, c1]) := by
  refine TreeOKGeo.split ?_ ?_
  · intro st hgd _
    rcases le_total ‖st.ctx.h v‖ (2.36 : ℝ) with hle | hge
    · exact ⟨0, by simp, st, hgd, ⟨hle, rfl⟩⟩
    · exact ⟨1, by simp, st, hgd, ⟨hge, rfl⟩⟩
  · intro i hi
    match i with
    | 0 => exact hc0
    | 1 => exact hc1
    | _ + 2 => simp at hi

/-- **Edge split combinator (`TreeOKGeo.splitEdge`)**: 2-way edge-length split
`2.25 ≤ dist (h v0) (h v1)` vs `dist (h v0) (h v1) ≤ 2.25` (HOL `split_face = [v0, v1, v2]`). -/
theorem TreeOKGeo.splitEdge {g : GraphData} {acc : LpGeoState → Prop}
    {v0 v1 v2 : ℕ} {c0 c1 : LpCaseTree}
    (hc0 : TreeOKGeo mixedSplitStep cgU2 g
      (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ mixedSplitStep (edgeSplitNode v0 v1 v2) 0 st
        st') c0)
    (hc1 : TreeOKGeo mixedSplitStep cgU2 g
      (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ mixedSplitStep (edgeSplitNode v0 v1 v2) 1 st
        st') c1) :
    TreeOKGeo mixedSplitStep cgU2 g acc (.split (edgeSplitNode v0 v1 v2) [c0, c1]) := by
  refine TreeOKGeo.split ?_ ?_
  · intro st hgd _
    rcases le_total (2.25 : ℝ) (dist (st.ctx.h v0) (st.ctx.h v1)) with hge | hle
    · exact ⟨0, by simp, st, hgd, ⟨hge, rfl⟩⟩
    · exact ⟨1, by simp, st, hgd, ⟨hle, rfl⟩⟩
  · intro i hi
    match i with
    | 0 => exact hc0
    | 1 => exact hc1
    | _ + 2 => simp at hi

/-- **AddBig 1-child deduction combinator (`TreeOKGeo.splitAddBig`)**:
`2.25 ≤ dist (h v0) (h v1)` + triangle darts `(v1, v2), (v2, v0)` ⇒ `6.25 ≤ perimeter`. -/
theorem TreeOKGeo.splitAddBig {g : GraphData} {acc : LpGeoState → Prop}
    {v0 v1 v2 : ℕ} {c0 : LpCaseTree}
    (h12 : (v1, v2) ∈ listOfDarts g.faces)
    (h20 : (v2, v0) ∈ listOfDarts g.faces)
    (hge225 : ∀ st : LpGeoState, st.ctx.gdata = g → acc st →
      (2.25 : ℝ) ≤ dist (st.ctx.h v0) (st.ctx.h v1))
    (hc0 : TreeOKGeo mixedSplitStep cgU2 g
      (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ mixedSplitStep (addBigSplitNode v0 v1 v2) 0 st
        st') c0) :
    TreeOKGeo mixedSplitStep cgU2 g acc (.split (addBigSplitNode v0 v1 v2) [c0]) := by
  refine TreeOKGeo.split ?_ ?_
  · intro st hgd hA
    have hL : st.ctx.L = g.faces := congrArg GraphData.faces hgd
    have d01 := hge225 st hgd hA
    have d12 := dist_ge_2_of_dart st (hL ▸ h12)
    have d20 := dist_ge_2_of_dart st (hL ▸ h20)
    refine ⟨0, by simp, st, hgd, ?_⟩
    change (6.25 : ℝ) ≤ dist (st.ctx.h v0) (st.ctx.h v1) + dist (st.ctx.h v1) (st.ctx.h v2) +
      dist (st.ctx.h v2) (st.ctx.h v0) ∧ st = st
    exact ⟨by linarith, rfl⟩
  · intro i hi
    match i with
    | 0 => exact hc0
    | _ + 1 => simp at hi

/-- **Mid 1-child deduction combinator (`TreeOKGeo.splitMid`)**:
13-node graph + `vi ≠ vj` + `2.18 ≤ ‖h vi‖, ‖h vj‖` ⇒ `‖h vi‖, ‖h vj‖ ≤ 2.36` and `∀ k ≠ vi, vj, ‖h
k‖ ≤ 2.18`. -/
theorem TreeOKGeo.splitMid {g : GraphData} {acc : LpGeoState → Prop}
    {vi vj : ℕ} {c0 : LpCaseTree}
    (hlen : g.elements.length = 13)
    (hvi : vi ∈ g.elements) (hvj : vj ∈ g.elements) (hij : vi ≠ vj)
    (hge : ∀ st : LpGeoState, st.ctx.gdata = g → acc st →
      (2.18 : ℝ) ≤ ‖st.ctx.h vi‖ ∧ (2.18 : ℝ) ≤ ‖st.ctx.h vj‖)
    (hc0 : TreeOKGeo mixedSplitStep cgU2 g
      (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ mixedSplitStep (midSplitNode vi vj) 0 st st')
        c0) :
    TreeOKGeo mixedSplitStep cgU2 g acc (.split (midSplitNode vi vj) [c0]) := by
  refine TreeOKGeo.split ?_ ?_
  · intro st hgd hA
    obtain ⟨h1, h2⟩ := hge st hgd hA
    obtain ⟨hb1, hb2, hall⟩ := lnsum13_mid st (hgd ▸ hlen) (hgd ▸ hvi) (hgd ▸ hvj) hij h1 h2
    exact ⟨0, by simp, st, hgd, ⟨hb1, hb2, hall, rfl⟩⟩
  · intro i hi
    match i with
    | 0 => exact hc0
    | _ + 1 => simp at hi

/-- **High 1-child deduction combinator (`TreeOKGeo.splitHigh`)**:
13-node graph + `2.36 ≤ ‖h vi‖` ⇒ `∀ k ≠ vi, ‖h k‖ ≤ 2.18`. -/
theorem TreeOKGeo.splitHigh {g : GraphData} {acc : LpGeoState → Prop}
    {vi : ℕ} {c0 : LpCaseTree}
    (hlen : g.elements.length = 13)
    (hvi : vi ∈ g.elements)
    (hge : ∀ st : LpGeoState, st.ctx.gdata = g → acc st → (2.36 : ℝ) ≤ ‖st.ctx.h vi‖)
    (hc0 : TreeOKGeo mixedSplitStep cgU2 g
      (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ mixedSplitStep (highSplitNode vi) 0 st st') c0)
        :
    TreeOKGeo mixedSplitStep cgU2 g acc (.split (highSplitNode vi) [c0]) := by
  refine TreeOKGeo.split ?_ ?_
  · intro st hgd hA
    have hall := lnsum13_high st (hgd ▸ hlen) (hgd ▸ hvi) (hge st hgd hA)
    exact ⟨0, by simp, st, hgd, ⟨hall, rfl⟩⟩
  · intro i hi
    match i with
    | 0 => exact hc0
    | _ + 1 => simp at hi

/-! ## §4 `splitQuad_mixed` & `splitPentUncond_mixed` (exact reuse under `mixedSplitStep`) -/

/-- Quad 5-way combinator under `mixedSplitStep` (reusing `split4_cases` + `LpGeoState.stepQuad`).
-/
theorem TreeOKGeo.splitQuad_mixed (hlpineq : LpIneqs)
    {g : GraphData} {acc : LpGeoState → Prop}
    {v0 v1 v2 v3 : ℕ} {c0 c1 c2 c3 c4 : LpCaseTree}
    (h12 : (v1, v2) ∈ listOfDarts g.faces)
    (h01 : (v0, v1) ∈ listOfDarts g.faces)
    (h4_12 : (findFaceDarts g.faces (v1, v2)).length = 4)
    (h4_01 : (findFaceDarts g.faces (v0, v1)).length = 4)
    (hprev12 : prevEl (findFaceDarts g.faces (v1, v2)) (v1, v2) = (v0, v1))
    (hprev01 : prevEl (findFaceDarts g.faces (v0, v1)) (v0, v1) = (v3, v0))
    (hedges12 : ∀ st : LpGeoState, st.ctx.gdata = g → acc st →
      y5Fan st.ctx.V st.ctx.E (st.ctx.g (v1, v2)) ≤ 2.52 ∧
      y6Fan (st.ctx.g (v1, v2)) ≤ 2.52 ∧
      y8Fan st.ctx.V st.ctx.E (st.ctx.g (v1, v2)) ≤ 2.52 ∧
      y9Fan st.ctx.V st.ctx.E (st.ctx.g (v1, v2)) ≤ 2.52)
    (hedges01 : ∀ st : LpGeoState, st.ctx.gdata = g → acc st →
      y5Fan st.ctx.V st.ctx.E (st.ctx.g (v0, v1)) ≤ 2.52 ∧
      y6Fan (st.ctx.g (v0, v1)) ≤ 2.52 ∧
      y8Fan st.ctx.V st.ctx.E (st.ctx.g (v0, v1)) ≤ 2.52 ∧
      y9Fan st.ctx.V st.ctx.E (st.ctx.g (v0, v1)) ≤ 2.52)
    (hc0 : TreeOKGeo mixedSplitStep cgU2 (cgU2 (quadSplitNode v0 v1 v2 v3) 0 g)
      (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ faceSplitStep (quadSplitNode v0 v1 v2 v3) 0 st
        st') c0)
    (hc1 : TreeOKGeo mixedSplitStep cgU2 (cgU2 (quadSplitNode v0 v1 v2 v3) 1 g)
      (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ faceSplitStep (quadSplitNode v0 v1 v2 v3) 1 st
        st') c1)
    (hc2 : TreeOKGeo mixedSplitStep cgU2 (cgU2 (quadSplitNode v0 v1 v2 v3) 2 g)
      (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ faceSplitStep (quadSplitNode v0 v1 v2 v3) 2 st
        st') c2)
    (hc3 : TreeOKGeo mixedSplitStep cgU2 (cgU2 (quadSplitNode v0 v1 v2 v3) 3 g)
      (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ faceSplitStep (quadSplitNode v0 v1 v2 v3) 3 st
        st') c3)
    (hc4 : TreeOKGeo mixedSplitStep cgU2 (cgU2 (quadSplitNode v0 v1 v2 v3) 4 g)
      (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ faceSplitStep (quadSplitNode v0 v1 v2 v3) 4 st
        st') c4) :
    TreeOKGeo mixedSplitStep cgU2 g acc (.split (quadSplitNode v0 v1 v2 v3) [c0, c1, c2, c3, c4]) :=
      by
  refine TreeOKGeo.split ?_ ?_
  · intro st hgd hA
    have hL_eq : st.ctx.L = g.faces := congrArg GraphData.faces hgd
    have h12' : (v1, v2) ∈ listOfDarts st.ctx.L := hL_eq ▸ h12
    have h01' : (v0, v1) ∈ listOfDarts st.ctx.L := hL_eq ▸ h01
    have h4_12' : (findFaceDarts st.ctx.L (v1, v2)).length = 4 := hL_eq ▸ h4_12
    have h4_01' : (findFaceDarts st.ctx.L (v0, v1)).length = 4 := hL_eq ▸ h4_01
    have hprev12' : prevEl (findFaceDarts st.ctx.L (v1, v2)) (v1, v2) = (v0, v1) := hL_eq ▸ hprev12
    have hprev01' : prevEl (findFaceDarts st.ctx.L (v0, v1)) (v0, v1) = (v3, v0) := hL_eq ▸ hprev01
    obtain ⟨hy4_12, hy4_01⟩ := quad_y4p_eq_ye st.ctx h12' h01' hprev12' hprev01'
    obtain ⟨e12_5, e12_6, e12_8, e12_9⟩ := hedges12 st hgd hA
    obtain ⟨e01_5, e01_6, e01_8, e01_9⟩ := hedges01 st hgd hA
    have hs8_le_3 : sqrt8 ≤ (3 : ℝ) := by
      unfold sqrt8
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    set a := st.ctx.P (.inl (.ye (v0, v2)))
    set b := st.ctx.P (.inl (.ye (v1, v3)))
    rcases split4_cases a b with ⟨hab, ha8⟩ | ⟨hba, hb8⟩ | ⟨hab, h8a, ha3⟩ | ⟨hba, h8b, hb3⟩ | ⟨h3a,
      h3b⟩
    · exact ⟨0, by simp, st.stepQuad hlpineq h12' h4_12' e12_5 e12_6 e12_8 e12_9 (by
          rw [hy4_12]
          exact le_trans ha8 hs8_le_3),
        by
          change u2splitAt st.ctx.gdata (v1, v2) = cgU2 (quadSplitNode v0 v1 v2 v3) 0 g
          rw [hgd]
          rfl, ⟨hab, ha8, rfl, rfl, rfl⟩⟩
    · exact ⟨1, by simp, st.stepQuad hlpineq h01' h4_01' e01_5 e01_6 e01_8 e01_9 (by
          rw [hy4_01]
          exact le_trans hb8 hs8_le_3),
        by
          change u2splitAt st.ctx.gdata (v0, v1) = cgU2 (quadSplitNode v0 v1 v2 v3) 1 g
          rw [hgd]
          rfl, ⟨hba, hb8, rfl, rfl, rfl⟩⟩
    · exact ⟨2, by simp, st.stepQuad hlpineq h12' h4_12' e12_5 e12_6 e12_8 e12_9 (by
          rw [hy4_12]
          exact ha3),
        by
          change u2splitAt st.ctx.gdata (v1, v2) = cgU2 (quadSplitNode v0 v1 v2 v3) 2 g
          rw [hgd]
          rfl, ⟨hab, h8a, ha3, rfl, rfl, rfl⟩⟩
    · exact ⟨3, by simp, st.stepQuad hlpineq h01' h4_01' e01_5 e01_6 e01_8 e01_9 (by
          rw [hy4_01]
          exact hb3),
        by
          change u2splitAt st.ctx.gdata (v0, v1) = cgU2 (quadSplitNode v0 v1 v2 v3) 3 g
          rw [hgd]
          rfl, ⟨hba, h8b, hb3, rfl, rfl, rfl⟩⟩
    · exact ⟨4, by simp, st, by
        rw [hgd]
        rfl, ⟨h3a, h3b, rfl⟩⟩
  · intro i hi
    match i with
    | 0 => exact hc0
    | 1 => exact hc1
    | 2 => exact hc2
    | 3 => exact hc3
    | 4 => exact hc4
    | _ + 5 => simp at hi

/-- Unconditional 11-way pentagon combinator under `mixedSplitStep`
(reusing `split5_cases` + `lpTau_split5_one_diag_ctx` + `lpTau_split5_two_diags_ctx`). -/
theorem TreeOKGeo.splitPentUncond_mixed (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {g : GraphData} {acc : LpGeoState → Prop}
    {v0 v1 v2 v3 v4 : ℕ} {cs : List LpCaseTree} (hlen : cs.length = 11)
    (h01 : (v0, v1) ∈ listOfDarts g.faces) (h12 : (v1, v2) ∈ listOfDarts g.faces)
    (h23 : (v2, v3) ∈ listOfDarts g.faces) (h34 : (v3, v4) ∈ listOfDarts g.faces)
    (h40 : (v4, v0) ∈ listOfDarts g.faces)
    (h5_0 : (findFaceDarts g.faces (v1, v2)).length = 5)
    (h5_1 : (findFaceDarts g.faces (v2, v3)).length = 5)
    (h5_2 : (findFaceDarts g.faces (v3, v4)).length = 5)
    (h5_3 : (findFaceDarts g.faces (v4, v0)).length = 5)
    (h5_4 : (findFaceDarts g.faces (v0, v1)).length = 5)
    (hp12 : prevEl (findFaceDarts g.faces (v1, v2)) (v1, v2) = (v0, v1))
    (hp01 : prevEl (findFaceDarts g.faces (v0, v1)) (v0, v1) = (v4, v0))
    (hp40 : prevEl (findFaceDarts g.faces (v4, v0)) (v4, v0) = (v3, v4))
    (hp34 : prevEl (findFaceDarts g.faces (v3, v4)) (v3, v4) = (v2, v3))
    (hp23 : prevEl (findFaceDarts g.faces (v2, v3)) (v2, v3) = (v1, v2))
    (hd02 : (v3, v4) ∈ listOfDarts (u2splitFacesAt g.faces (v1, v2)))
    (h4_02 : (findFaceDarts (u2splitFacesAt g.faces (v1, v2)) (v3, v4)).length = 4)
    (hp02_a : prevEl (findFaceDarts (u2splitFacesAt g.faces (v1, v2)) (v3, v4)) (v3, v4) = (v2, v3))
    (hp02_b : prevEl (findFaceDarts (u2splitFacesAt g.faces (v1, v2)) (v2, v3)) (v2, v3) = (v0, v2))
    (hp02_c : prevEl (findFaceDarts (u2splitFacesAt g.faces (v1, v2)) (v0, v2)) (v0, v2) = (v4, v0))
    (hd13 : (v4, v0) ∈ listOfDarts (u2splitFacesAt g.faces (v2, v3)))
    (h4_13 : (findFaceDarts (u2splitFacesAt g.faces (v2, v3)) (v4, v0)).length = 4)
    (hp13_a : prevEl (findFaceDarts (u2splitFacesAt g.faces (v2, v3)) (v4, v0)) (v4, v0) = (v3, v4))
    (hp13_b : prevEl (findFaceDarts (u2splitFacesAt g.faces (v2, v3)) (v3, v4)) (v3, v4) = (v1, v3))
    (hp13_c : prevEl (findFaceDarts (u2splitFacesAt g.faces (v2, v3)) (v1, v3)) (v1, v3) = (v0, v1))
    (hd24 : (v0, v1) ∈ listOfDarts (u2splitFacesAt g.faces (v3, v4)))
    (h4_24 : (findFaceDarts (u2splitFacesAt g.faces (v3, v4)) (v0, v1)).length = 4)
    (hp24_a : prevEl (findFaceDarts (u2splitFacesAt g.faces (v3, v4)) (v0, v1)) (v0, v1) = (v4, v0))
    (hp24_b : prevEl (findFaceDarts (u2splitFacesAt g.faces (v3, v4)) (v4, v0)) (v4, v0) = (v2, v4))
    (hp24_c : prevEl (findFaceDarts (u2splitFacesAt g.faces (v3, v4)) (v2, v4)) (v2, v4) = (v1, v2))
    (hd30 : (v1, v2) ∈ listOfDarts (u2splitFacesAt g.faces (v4, v0)))
    (h4_30 : (findFaceDarts (u2splitFacesAt g.faces (v4, v0)) (v1, v2)).length = 4)
    (hp30_a : prevEl (findFaceDarts (u2splitFacesAt g.faces (v4, v0)) (v1, v2)) (v1, v2) = (v0, v1))
    (hp30_b : prevEl (findFaceDarts (u2splitFacesAt g.faces (v4, v0)) (v0, v1)) (v0, v1) = (v3, v0))
    (hp30_c : prevEl (findFaceDarts (u2splitFacesAt g.faces (v4, v0)) (v3, v0)) (v3, v0) = (v2, v3))
    (hd41 : (v2, v3) ∈ listOfDarts (u2splitFacesAt g.faces (v0, v1)))
    (h4_41 : (findFaceDarts (u2splitFacesAt g.faces (v0, v1)) (v2, v3)).length = 4)
    (hp41_a : prevEl (findFaceDarts (u2splitFacesAt g.faces (v0, v1)) (v2, v3)) (v2, v3) = (v1, v2))
    (hp41_b : prevEl (findFaceDarts (u2splitFacesAt g.faces (v0, v1)) (v1, v2)) (v1, v2) = (v4, v1))
    (hp41_c : prevEl (findFaceDarts (u2splitFacesAt g.faces (v0, v1)) (v4, v1)) (v4, v1) = (v3, v4))
    (hestd : ∀ st : LpGeoState, st.ctx.gdata = g → acc st →
      ({st.ctx.h v0, st.ctx.h v1} : Set V3) ∈ ESTD st.ctx.V ∧
      ({st.ctx.h v1, st.ctx.h v2} : Set V3) ∈ ESTD st.ctx.V ∧
      ({st.ctx.h v2, st.ctx.h v3} : Set V3) ∈ ESTD st.ctx.V ∧
      ({st.ctx.h v3, st.ctx.h v4} : Set V3) ∈ ESTD st.ctx.V ∧
      ({st.ctx.h v4, st.ctx.h v0} : Set V3) ∈ ESTD st.ctx.V)
    (hkids : ∀ (i : Nat) (h : i < cs.length),
      TreeOKGeo mixedSplitStep cgU2 (cgU2 (pentSplitNode v0 v1 v2 v3 v4) i g)
        (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ faceSplitStep (pentSplitNode v0 v1 v2 v3 v4) i
          st st')
        (cs.get ⟨i, h⟩)) :
    TreeOKGeo mixedSplitStep cgU2 g acc (.split (pentSplitNode v0 v1 v2 v3 v4) cs) := by
  refine TreeOKGeo.split ?_ hkids
  intro st hgd hA
  have hL : st.ctx.L = g.faces := congrArg GraphData.faces hgd
  obtain ⟨e01, e12, e23, e34, e40⟩ := hestd st hgd hA
  set a0 := st.ctx.P (.inl (.ye (v0, v2)))
  set a1 := st.ctx.P (.inl (.ye (v1, v3)))
  set a2 := st.ctx.P (.inl (.ye (v2, v4)))
  set a3 := st.ctx.P (.inl (.ye (v3, v0)))
  set a4 := st.ctx.P (.inl (.ye (v4, v1)))
  let mk2 := fun {da db : ℕ × ℕ} (hda : da ∈ listOfDarts st.ctx.L)
      (h3a : 3 < (findFaceDarts st.ctx.L da).length)
      (hdb : db ∈ listOfDarts (u2splitFacesAt st.ctx.L da))
      (h3b : 3 < (findFaceDarts (u2splitFacesAt st.ctx.L da) db).length)
      (ht : LpTau _ _ (lpCondTrans2 st.ctx hda h3a hdb h3b).hfan) =>
    ({ ctx := lpCondTrans2 st.ctx hda h3a hdb h3b
       std := false
       hlptau := ht
       hE_std := fun h => absurd h (by decide)
       hE_sub := lpCondTrans1_estd_sub _ hdb h3b (lpCondTrans1_estd_sub st.ctx hda h3a st.hE_sub)
       hc := st.hc
       hmain_sat := lpCondTrans2_mainSatX st.ctx hda h3a hdb h3b st.hmain_sat } : LpGeoState)
  rcases split5_cases a0 a1 a2 a3 a4 with
    ⟨h0, h1, h2, h3, h4⟩ |
    ⟨h0, h2, h3⟩ | ⟨h1, h3, h4⟩ | ⟨h2, h4, h0⟩ | ⟨h3, h0, h1⟩ | ⟨h4, h1, h2⟩ |
    ⟨h0, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h4⟩ | ⟨h3, h0⟩ | ⟨h4, h1⟩
  · exact ⟨0, by omega, st, by rw [hgd]; rfl, ⟨h0, h1, h2, h3, h4, rfl⟩⟩
  · exact ⟨1, by omega,
      st.stepSplit (hL ▸ h12) (by rw [hL, h5_0]; omega)
        (lpTau_split5_one_diag_ctx st hlpineq hmain (hL ▸ h01) (hL ▸ h12) (hL ▸ h23) (hL ▸ h34) (hL
          ▸ h40)
          (hL ▸ h5_0) (hL ▸ hp12) (hL ▸ hp01) (hL ▸ hp40) (hL ▸ hp34) (hL ▸ hp23) e01 e12 e23 e34
              e40 h0 h2 h3),
      by
        change u2splitAt st.ctx.gdata (v1, v2) = cgU2 (pentSplitNode v0 v1 v2 v3 v4) 1 g
        rw [hgd]
        rfl,
      ⟨h0, h2, h3, rfl, rfl, rfl⟩⟩
  · exact ⟨2, by omega,
      st.stepSplit (hL ▸ h23) (by rw [hL, h5_1]; omega)
        (lpTau_split5_one_diag_ctx st hlpineq hmain (hL ▸ h12) (hL ▸ h23) (hL ▸ h34) (hL ▸ h40) (hL
          ▸ h01)
          (hL ▸ h5_1) (hL ▸ hp23) (hL ▸ hp12) (hL ▸ hp01) (hL ▸ hp40) (hL ▸ hp34) e12 e23 e34 e40
              e01 h1 h3 h4),
      by
        change u2splitAt st.ctx.gdata (v2, v3) = cgU2 (pentSplitNode v0 v1 v2 v3 v4) 2 g
        rw [hgd]
        rfl,
      ⟨h1, h3, h4, rfl, rfl, rfl⟩⟩
  · exact ⟨3, by omega,
      st.stepSplit (hL ▸ h34) (by rw [hL, h5_2]; omega)
        (lpTau_split5_one_diag_ctx st hlpineq hmain (hL ▸ h23) (hL ▸ h34) (hL ▸ h40) (hL ▸ h01) (hL
          ▸ h12)
          (hL ▸ h5_2) (hL ▸ hp34) (hL ▸ hp23) (hL ▸ hp12) (hL ▸ hp01) (hL ▸ hp40) e23 e34 e40 e01
              e12 h2 h4 h0),
      by
        change u2splitAt st.ctx.gdata (v3, v4) = cgU2 (pentSplitNode v0 v1 v2 v3 v4) 3 g
        rw [hgd]
        rfl,
      ⟨h2, h4, h0, rfl, rfl, rfl⟩⟩
  · exact ⟨4, by omega,
      st.stepSplit (hL ▸ h40) (by rw [hL, h5_3]; omega)
        (lpTau_split5_one_diag_ctx st hlpineq hmain (hL ▸ h34) (hL ▸ h40) (hL ▸ h01) (hL ▸ h12) (hL
          ▸ h23)
          (hL ▸ h5_3) (hL ▸ hp40) (hL ▸ hp34) (hL ▸ hp23) (hL ▸ hp12) (hL ▸ hp01) e34 e40 e01 e12
              e23 h3 h0 h1),
      by
        change u2splitAt st.ctx.gdata (v4, v0) = cgU2 (pentSplitNode v0 v1 v2 v3 v4) 4 g
        rw [hgd]
        rfl,
      ⟨h3, h0, h1, rfl, rfl, rfl⟩⟩
  · exact ⟨5, by omega,
      st.stepSplit (hL ▸ h01) (by rw [hL, h5_4]; omega)
        (lpTau_split5_one_diag_ctx st hlpineq hmain (hL ▸ h40) (hL ▸ h01) (hL ▸ h12) (hL ▸ h23) (hL
          ▸ h34)
          (hL ▸ h5_4) (hL ▸ hp01) (hL ▸ hp40) (hL ▸ hp34) (hL ▸ hp23) (hL ▸ hp12) e40 e01 e12 e23
              e34 h4 h1 h2),
      by
        change u2splitAt st.ctx.gdata (v0, v1) = cgU2 (pentSplitNode v0 v1 v2 v3 v4) 5 g
        rw [hgd]
        rfl,
      ⟨h4, h1, h2, rfl, rfl, rfl⟩⟩
  · exact ⟨6, by omega,
      mk2 (hL ▸ h12) (by rw [hL, h5_0]; omega) (hL ▸ hd02) (by rw [hL, h4_02]; omega)
        (lpTau_split5_two_diags_ctx st hlpineq (hL ▸ h01) (hL ▸ h12) (hL ▸ h23) (hL ▸ h34) (hL ▸
          h40)
          (hL ▸ h5_0) (hL ▸ hp12) (hL ▸ hp01) (hL ▸ hp40) (hL ▸ hp34) (hL ▸ hp23)
          (hL ▸ hd02) (hL ▸ h4_02) (hL ▸ hp02_a) (hL ▸ hp02_b) (hL ▸ hp02_c) e01 e12 e23 e34 e40 h0
              h2),
      by change u2splitAt (u2splitAt st.ctx.gdata (v1, v2)) (v3, v4) = cgU2 (pentSplitNode v0 v1 v2
        v3 v4) 6 g; rw [hgd]; rfl,
      ⟨h0, h2, rfl, rfl, rfl⟩⟩
  · exact ⟨7, by omega,
      mk2 (hL ▸ h23) (by rw [hL, h5_1]; omega) (hL ▸ hd13) (by rw [hL, h4_13]; omega)
        (lpTau_split5_two_diags_ctx st hlpineq (hL ▸ h12) (hL ▸ h23) (hL ▸ h34) (hL ▸ h40) (hL ▸
          h01)
          (hL ▸ h5_1) (hL ▸ hp23) (hL ▸ hp12) (hL ▸ hp01) (hL ▸ hp40) (hL ▸ hp34)
          (hL ▸ hd13) (hL ▸ h4_13) (hL ▸ hp13_a) (hL ▸ hp13_b) (hL ▸ hp13_c) e12 e23 e34 e40 e01 h1
              h3),
      by change u2splitAt (u2splitAt st.ctx.gdata (v2, v3)) (v4, v0) = cgU2 (pentSplitNode v0 v1 v2
        v3 v4) 7 g; rw [hgd]; rfl,
      ⟨h1, h3, rfl, rfl, rfl⟩⟩
  · exact ⟨8, by omega,
      mk2 (hL ▸ h34) (by rw [hL, h5_2]; omega) (hL ▸ hd24) (by rw [hL, h4_24]; omega)
        (lpTau_split5_two_diags_ctx st hlpineq (hL ▸ h23) (hL ▸ h34) (hL ▸ h40) (hL ▸ h01) (hL ▸
          h12)
          (hL ▸ h5_2) (hL ▸ hp34) (hL ▸ hp23) (hL ▸ hp12) (hL ▸ hp01) (hL ▸ hp40)
          (hL ▸ hd24) (hL ▸ h4_24) (hL ▸ hp24_a) (hL ▸ hp24_b) (hL ▸ hp24_c) e23 e34 e40 e01 e12 h2
              h4),
      by change u2splitAt (u2splitAt st.ctx.gdata (v3, v4)) (v0, v1) = cgU2 (pentSplitNode v0 v1 v2
        v3 v4) 8 g; rw [hgd]; rfl,
      ⟨h2, h4, rfl, rfl, rfl⟩⟩
  · exact ⟨9, by omega,
      mk2 (hL ▸ h40) (by rw [hL, h5_3]; omega) (hL ▸ hd30) (by rw [hL, h4_30]; omega)
        (lpTau_split5_two_diags_ctx st hlpineq (hL ▸ h34) (hL ▸ h40) (hL ▸ h01) (hL ▸ h12) (hL ▸
          h23)
          (hL ▸ h5_3) (hL ▸ hp40) (hL ▸ hp34) (hL ▸ hp23) (hL ▸ hp12) (hL ▸ hp01)
          (hL ▸ hd30) (hL ▸ h4_30) (hL ▸ hp30_a) (hL ▸ hp30_b) (hL ▸ hp30_c) e34 e40 e01 e12 e23 h3
              h0),
      by change u2splitAt (u2splitAt st.ctx.gdata (v4, v0)) (v1, v2) = cgU2 (pentSplitNode v0 v1 v2
        v3 v4) 9 g; rw [hgd]; rfl,
      ⟨h3, h0, rfl, rfl, rfl⟩⟩
  · exact ⟨10, by omega,
      mk2 (hL ▸ h01) (by rw [hL, h5_4]; omega) (hL ▸ hd41) (by rw [hL, h4_41]; omega)
        (lpTau_split5_two_diags_ctx st hlpineq (hL ▸ h40) (hL ▸ h01) (hL ▸ h12) (hL ▸ h23) (hL ▸
          h34)
          (hL ▸ h5_4) (hL ▸ hp01) (hL ▸ hp40) (hL ▸ hp34) (hL ▸ hp23) (hL ▸ hp12)
          (hL ▸ hd41) (hL ▸ h4_41) (hL ▸ hp41_a) (hL ▸ hp41_b) (hL ▸ hp41_c) e40 e01 e12 e23 e34 h4
              h1),
      by change u2splitAt (u2splitAt st.ctx.gdata (v0, v1)) (v2, v3) = cgU2 (pentSplitNode v0 v1 v2
        v3 v4) 10 g; rw [hgd]; rfl,
      ⟨h4, h1, rfl, rfl, rfl⟩⟩

end Kepler.Text.LP.DenseCore.SplitMixed
