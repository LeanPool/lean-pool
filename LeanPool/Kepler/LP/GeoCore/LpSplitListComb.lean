/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: U2FaceSplit, LpSplitListComb
module

public import LeanPool.Kepler.LP.GeoCore.LpGraphIsoBridge

/-! ### Section: `U2FaceSplit` -/

@[expose] public section

section
namespace Kepler.Text.LP.G5

open Kepler.Text.LP

/-! ## §1 The `split_list` face-table split (mirror of `gen_farkas.split_list`) -/

/--
`rotate_l(xs, i) = xs[i:] + xs[:i]` (Python mirror; `i` coincides with Python when crossing borders
Model effects are given in the saturation syntax of `drop` / `take`).
-/
def u2rotL {α : Type} (xs : List α) (i : Nat) : List α := xs.drop i ++ xs.take i

/--
Flyspeck's `split_list` rotates the face containing the dart so that the dart occupies
positions 1 and 2. A face of length at most three is kept. A longer face is replaced
by `rf.take 3` and `rf.head :: rf.drop 2`, leaving the other faces in order.
`dart` does not return to the original table on any face (Python side is abnormal; this definition
takes the full function so that
`cgU2` can be calculated everywhere - SELFCHECK ensures that the real split does not touch the arm.
-/
def u2splitFacesAt : List (List Nat) → Nat × Nat → List (List Nat)
  | [], _ => []
  | f :: rest, d =>
      let prs := f.zip (GraphData.rot1 f)
      if d ∈ prs then
        let rf0 := u2rotL f (prs.idxOf d)
        let rf := rf0.getLastD 0 :: rf0.dropLast
        if rf.length ≤ 3 then rf :: rest
        else rf.take 3 :: (rf.headD 0 :: rf.drop 2) :: rest
      else f :: u2splitFacesAt rest d

/--
`split_list(hyp_list, dart)`'s `GraphData`-level form.
-/
def u2splitAt (g : GraphData) (dart : Nat × Nat) : GraphData :=
  { faces := u2splitFacesAt g.faces dart }

/-! ## §2 The split-children dispatch (mirror of `terminal_records`) -/

/--
Flyspeck references: `rotate_l(list_pairs(sface), 1)`.
`Nat` (`.dat` spit coordinates are not negative; negative values appear only at cross-border retreat
arm and do not participate in real
Dispatch - Generator SELFCHECK cross-checks by node).
-/
def u2splitDarts (sf : List Int) : List (Nat × Nat) :=
  (u2rotL (sf.zip (u2rotL sf 1)) 1).map
    (fun p => (p.1.natAbs, p.2.natAbs))

/--
Quad subchart function: `[s13, s24, s13, s24, g]` (`terminal_records` word for word).
Crossing back to `g`.
-/
def u2quadKids (sf : List Int) (g : GraphData) : Nat → GraphData :=
  let s13 := u2splitAt g ((sf.getD 1 0).natAbs, (sf.getD 2 0).natAbs)
  let s24 := u2splitAt g ((sf.getD 0 0).natAbs, (sf.getD 1 0).natAbs)
  fun i =>
    match i with
    | 0 => s13
    | 1 => s24
    | 2 => s13
    | 3 => s24
    | _ => g

/--
Pent sub-chart function: `[g] ++ singles ++ twos` (11 subs); `twos[i]` in
`singles[i]` Up press `d2[i] = darts[(i+2) % 5]` and cut again.
-/
def u2pentKids (sf : List Int) (g : GraphData) : Nat → GraphData :=
  let darts := u2splitDarts sf
  let singles := darts.map (fun d => u2splitAt g d)
  let d2 := u2rotL darts 2
  let twos := (d2.zip singles).map (fun p => u2splitAt p.2 p.1)
  fun i =>
    match i with
    | 0 => g
    | i + 1 => if i < 5 then singles.getD i g else twos.getD (i - 5) g

/--
Hex subchart function: `[g] ++ singles` (7 sub).
-/
def u2hexKids (sf : List Int) (g : GraphData) : Nat → GraphData :=
  let darts := u2splitDarts sf
  let singles := darts.map (fun d => u2splitAt g d)
  fun i =>
    match i with
    | 0 => g
    | i + 1 => singles.getD i g

/--
**U2 subchart function** (Lean mirror for `terminal_records`; HOL)
`split_list_hyp` Extension: The seven-type (tri/edge/s218/s236/mid/high/addBig) constant, etc.
Quad/pent/hex in sequence dispatch.
-/
def cgU2 (n : LpSplitNode) (i : Nat) (g : GraphData) : GraphData :=
  match n.splitType, n.splitFace with
  | .quad, sf => u2quadKids sf g i
  | .pent, sf => u2pentKids sf g i
  | .hex, sf => u2hexKids sf g i
  | _, _ => g

/-! ## §3 Toy Sanity Check (All `rfl`; Not a Real Graph, Only Verifies Computability of §1/§2
Definitions) -/

section ToyChecks

/--
Five rings cut at gart (1,2): rotateL 0 after rotateR1 to
`[5,1,2,3,4]`, 5 > 3 > `[5,1,2]` and `[5,2,3,4]` (`[rf[0]] + rf[2:]`).
-/
def toyFaces : List (List Nat) := [[1, 2, 3, 4, 5], [5, 4, 3]]

theorem toySplit13 : u2splitFacesAt toyFaces (1, 2)
    = [[5, 1, 2], [5, 2, 3, 4], [5, 4, 3]] := rfl

theorem toySplitMiss : u2splitFacesAt toyFaces (1, 5) = toyFaces := rfl

/--
Quad dispatch: = son 0/2 = s13, = son 1/3 = s24, = son 4 = former.
-/
def toyQuad : LpSplitNode := ⟨.quad, [0, 1, 2, 3]⟩
/-- Two-face graph used to illustrate a split of a quadrilateral. -/
def toyG : GraphData := { faces := [[0, 1, 2, 3], [3, 2, 4]] }

theorem toyQuadKid0 : cgU2 toyQuad 0 toyG = u2splitAt toyG (1, 2) := rfl
theorem toyQuadKid4 : cgU2 toyQuad 4 toyG = toyG := rfl

/--
Heterotype (tri): Sub-chart = original.
-/
theorem toyTriKid : cgU2 ⟨.tri, [0, 1, 2]⟩ 0 toyG = toyG := rfl

end ToyChecks

/-! ## §4 Axiom probes -/


end Kepler.Text.LP.G5
end

/-! ### Section: `LpSplitListComb` -/
section
namespace Kepler.Text.LP.GeoCore.SplitListComb

open Kepler.Assembly (listPairs listOfDarts findFaceDarts nextEl prevEl eList fList nList GoodList)
open Kepler.Graphs (fgraph)
open Kepler.Text.TameLp (listOfElements elementsOfList)
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Bridge

/-! ## §0 `lsumR` permutation invariance -/

theorem lsumR_perm {l₁ l₂ : List ℝ} (h : l₁.Perm l₂) : lsumR l₁ = lsumR l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [lsumR, ih]
  | swap x y l => simp only [lsumR]; ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## §1 Cyclic rotation (`u2rotL`) & `listPairs` helpers -/

private theorem getLastD_eq_getLast_of_ne_nil {α : Type} :
    ∀ (l : List α) (d0 : α) (hne : l ≠ []), l.getLastD d0 = l.getLast hne
  | [], _, hne => absurd rfl hne
  | [x], _, _ => rfl
  | _ :: y :: t, d0, _ => by
    rw [List.getLastD_cons, getLastD_eq_getLast_of_ne_nil (y :: t) _ (List.cons_ne_nil y t),
      List.getLast_cons (List.cons_ne_nil y t)]

private theorem getLastD_append_singleton {α : Type} (l : List α) (a d0 : α) :
    (l ++ [a]).getLastD d0 = a := by
  rw [getLastD_eq_getLast_of_ne_nil _ _ (List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil a
    []))]
  exact List.getLast_append_singleton l

theorem u2rotL_perm {α : Type} (xs : List α) (i : Nat) : (u2rotL xs i).Perm xs := by
  unfold u2rotL
  exact (List.perm_append_comm).trans (by rw [List.take_append_drop])

theorem u2rotL_length {α : Type} (xs : List α) (i : Nat) : (u2rotL xs i).length = xs.length :=
  (u2rotL_perm xs i).length_eq

theorem u2rotL_one_cons {α : Type} (a : α) (rest : List α) :
    u2rotL (a :: rest) 1 = rest ++ [a] := by
  simp [u2rotL]

theorem u2rotL_succ_cons {α : Type} (a : α) (rest : List α) (i : Nat) (hi : i ≤ rest.length) :
    u2rotL (a :: rest) (i + 1) = u2rotL (rest ++ [a]) i := by
  unfold u2rotL
  rw [List.drop_succ_cons, List.take_succ_cons, List.drop_append_of_le_length hi,
    List.take_append_of_le_length hi, List.append_assoc]
  rfl

theorem listPairs_rot1 {α : Type} (a : α) (rest : List α) :
    listPairs (rest ++ [a]) = u2rotL (listPairs (a :: rest)) 1 := by
  cases rest with
  | nil => simp [listPairs, u2rotL]
  | cons b tl =>
    simp only [listPairs, u2rotL, List.cons_append, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.zip_cons_cons]
    have hlen : (b :: tl).length = (tl ++ [a]).length := by simp
    change ((b :: tl) ++ [a]).zip ((tl ++ [a]) ++ [b]) = (b :: tl).zip (tl ++ [a]) ++ [(a, b)]
    rw [List.zip_append hlen]
    rfl

theorem listPairs_u2rotL {α : Type} (l : List α) (i : Nat) (hi : i ≤ l.length) :
    listPairs (u2rotL l i) = u2rotL (listPairs l) i := by
  induction i generalizing l with
  | zero => simp [u2rotL]
  | succ k ih =>
    cases l with
    | nil => simp at hi
    | cons a rest =>
      have hk : k ≤ rest.length := by simp at hi; omega
      have hlen_r : (rest ++ [a]).length = rest.length + 1 := by simp
      rw [u2rotL_succ_cons a rest k hk, ih (rest ++ [a]) (by omega), listPairs_rot1]
      cases rest with
      | nil =>
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst hk0; simp [u2rotL, listPairs]
      | cons b tl =>
        have hcons : listPairs (a :: b :: tl) = (a, b) :: (b :: tl).zip (tl ++ [a]) := by
          simp [listPairs]
        rw [hcons, u2rotL_one_cons, u2rotL_succ_cons _ _ k (by simp at hk ⊢; omega)]

theorem cons_getLastD_dropLast_eq_u2rotL {α : Type} (d0 : α) (l : List α) (hne : l ≠ []) :
    l.getLastD d0 :: l.dropLast = u2rotL l (l.length - 1) := by
  rcases List.exists_cons_of_ne_nil hne with ⟨a, rest, rfl⟩
  clear hne
  cases rest with
  | nil => simp [u2rotL]
  | cons b tl =>
    have hdl := List.dropLast_append_getLast (List.cons_ne_nil b tl)
    have hlen_dl : (b :: tl).dropLast.length = (b :: tl).length - 1 := List.length_dropLast
    have hsplit : a :: b :: tl = (a :: (b :: tl).dropLast) ++ [(b :: tl).getLast (List.cons_ne_nil b
      tl)] := by
      change a :: b :: tl = a :: ((b :: tl).dropLast ++ [(b :: tl).getLast (List.cons_ne_nil b tl)])
      rw [hdl]
    have hlast_eq : (a :: b :: tl).getLastD d0 = (b :: tl).getLast (List.cons_ne_nil b tl) := by
      rw [List.getLastD_cons, getLastD_eq_getLast_of_ne_nil (b :: tl) a (List.cons_ne_nil b tl)]
    have hlen_pre : (a :: (b :: tl).dropLast).length = (b :: tl).length := by
      simp [hlen_dl]
    unfold u2rotL
    rw [show (a :: b :: tl).length - 1 = (a :: (b :: tl).dropLast).length from by simp [hlen_dl]]
    conv_rhs => rw [hsplit]
    rw [List.drop_left, List.take_left, hlast_eq]
    rfl

theorem nextEl_rot1 {α : Type} [BEq α] [LawfulBEq α] {a : α} {rest : List α}
    (hn : (a :: rest).Nodup) {x : α} (hx : x ∈ a :: rest) :
    nextEl (rest ++ [a]) x = nextEl (a :: rest) x := by
  have hne_a : a ∉ rest := (List.nodup_cons.mp hn).1
  cases rest with
  | nil => rfl
  | cons b tl =>
    rcases List.mem_cons.mp hx with rfl | hxr
    · have hidx1 : (x :: b :: tl).idxOf x = 0 := List.idxOf_cons_self
      have hidx2 : ((b :: tl) ++ [x]).idxOf x = (b :: tl).length := by
        rw [List.idxOf_append_of_notMem hne_a, List.idxOf_cons_self, add_zero]
      unfold nextEl
      rw [hidx1, hidx2]
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel,
        ite_true, List.cons_append, List.headD_cons]
      simp
    · have hxa : x ≠ a := fun h => hne_a (h ▸ hxr)
      have hidx1 : (a :: b :: tl).idxOf x = (b :: tl).idxOf x + 1 :=
        List.idxOf_cons_ne _ (by simp [hxa.symm])
      have hidx2 : ((b :: tl) ++ [a]).idxOf x = (b :: tl).idxOf x :=
        List.idxOf_append_of_mem hxr
      have hlt : (b :: tl).idxOf x < (b :: tl).length := List.idxOf_lt_length_of_mem hxr
      have hlt' : (b :: tl).idxOf x < tl.length + 1 := by simpa using hlt
      unfold nextEl
      rw [hidx1, hidx2]
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel]
      by_cases hlast : (b :: tl).idxOf x = tl.length
      · have hc1 : (b :: tl).idxOf x + 1 = tl.length + 1 := by omega
        have hc2 : (b :: tl).idxOf x ≠ tl.length + 1 := by omega
        rw [ite_eq_right hc2, ite_eq_left hc1]
        simp only [List.headD_cons]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
        have hsub : (b :: tl).idxOf x + 1 - (b :: tl).length = 0 := by simp; omega
        rw [hsub]; rfl
      · have hc1 : (b :: tl).idxOf x + 1 ≠ tl.length + 1 := by omega
        have hc2 : (b :: tl).idxOf x ≠ tl.length + 1 := by omega
        rw [ite_eq_right hc2, ite_eq_right hc1]
        have hlt2 : (b :: tl).idxOf x + 1 < (b :: tl).length := by simp; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt2,
          List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_succ,
          List.getElem?_cons_succ]

theorem nextEl_u2rotL {α : Type} [BEq α] [LawfulBEq α] {s : List α} (hn : s.Nodup)
    (i : Nat) (hi : i ≤ s.length) {x : α} (hx : x ∈ s) :
    nextEl (u2rotL s i) x = nextEl s x := by
  induction i generalizing s with
  | zero => simp [u2rotL]
  | succ k ih =>
    cases s with
    | nil => cases hx
    | cons a rest =>
      have hk : k ≤ rest.length := by simp at hi; omega
      rw [u2rotL_succ_cons a rest k hk]
      have hperm : (rest ++ [a]).Perm (a :: rest) := List.perm_append_singleton a rest
      rw [ih (hperm.nodup_iff.mpr hn) (by simp; omega) (hperm.mem_iff.mpr hx)]
      exact nextEl_rot1 hn hx

theorem prevEl_rot1 {α : Type} [DecidableEq α] {a : α} {rest : List α}
    (hn : (a :: rest).Nodup) {x : α} (hx : x ∈ a :: rest) :
    prevEl (rest ++ [a]) x = prevEl (a :: rest) x := by
  have hperm : (rest ++ [a]).Perm (a :: rest) := List.perm_append_singleton a rest
  have hxr' : x ∈ rest ++ [a] := hperm.mem_iff.mpr hx
  have hne_a : a ∉ rest := (List.nodup_cons.mp hn).1
  cases rest with
  | nil => simp only [List.nil_append]
  | cons b tl =>
    rcases List.mem_cons.mp hx with rfl | hxr
    · have hidx1 : (x :: b :: tl).idxOf x = 0 := List.idxOf_cons_self
      have hidx2 : ((b :: tl) ++ [x]).idxOf x = (b :: tl).length := by
        rw [List.idxOf_append_of_notMem hne_a, List.idxOf_cons_self, add_zero]
      unfold prevEl
      rw [ite_eq_right (not_not.mpr hxr'), ite_eq_right (not_not.mpr hx), hidx1, hidx2, ite_eq_left
        rfl,
        ite_eq_right (by simp)]
      have hlt : (b :: tl).length - 1 < (b :: tl).length := by simp
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
        List.getElem?_eq_getElem hlt, Option.getD_some,
        List.getLastD_cons, getLastD_eq_getLast_of_ne_nil (b :: tl) x (List.cons_ne_nil b tl),
        List.getLast_eq_getElem]
    · have hxa : x ≠ a := fun h => hne_a (h ▸ hxr)
      have hidx1 : (a :: b :: tl).idxOf x = (b :: tl).idxOf x + 1 :=
        List.idxOf_cons_ne _ hxa.symm
      have hidx2 : ((b :: tl) ++ [a]).idxOf x = (b :: tl).idxOf x :=
        List.idxOf_append_of_mem hxr
      unfold prevEl
      rw [ite_eq_right (not_not.mpr hxr'), ite_eq_right (not_not.mpr hx), hidx1, hidx2]
      by_cases h0 : (b :: tl).idxOf x = 0
      · rw [ite_eq_left h0, ite_eq_right (by omega), h0]
        simp only [Nat.add_sub_cancel, List.getD_cons_zero]
        exact getLastD_append_singleton (b :: tl) a x
      · rw [ite_eq_right h0, ite_eq_right (by omega)]
        have hlt : (b :: tl).idxOf x - 1 < (b :: tl).length := by
          have := List.idxOf_lt_length_of_mem hxr; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
          List.getD_eq_getElem?_getD]
        have hsub : (b :: tl).idxOf x + 1 - 1 = (b :: tl).idxOf x := by omega
        rw [hsub]
        cases hk : (b :: tl).idxOf x with
        | zero => exact absurd hk h0
        | succ m =>
          simp only [Nat.add_sub_cancel, List.getElem?_cons_succ]

theorem prevEl_u2rotL {α : Type} [DecidableEq α] {s : List α} (hn : s.Nodup)
    (i : Nat) (hi : i ≤ s.length) {x : α} (hx : x ∈ s) :
    prevEl (u2rotL s i) x = prevEl s x := by
  induction i generalizing s with
  | zero => simp [u2rotL]
  | succ k ih =>
    cases s with
    | nil => cases hx
    | cons a rest =>
      have hk : k ≤ rest.length := by simp at hi; omega
      rw [u2rotL_succ_cons a rest k hk]
      have hperm : (rest ++ [a]).Perm (a :: rest) := List.perm_append_singleton a rest
      rw [ih (hperm.nodup_iff.mpr hn) (by simp; omega) (hperm.mem_iff.mpr hx)]
      exact prevEl_rot1 hn hx

/-! ## §2 Exact structure of `listPairs` on a rotated face `w1 :: v :: w :: u :: tail` -/

theorem listPairs_four_plus (w1 v w u : Nat) (tail : List Nat) :
    listPairs (w1 :: v :: w :: u :: tail) =
      (w1, v) :: (v, w) :: (w, u) :: (u :: tail).zip (tail ++ [w1]) := by
  simp [listPairs]

theorem listPairs_split_tri (w1 v w : Nat) :
    listPairs [w1, v, w] = [(w1, v), (v, w), (w, w1)] := rfl

theorem listPairs_split_rest (w1 w u : Nat) (tail : List Nat) :
    listPairs (w1 :: w :: u :: tail) =
      (w1, w) :: (w, u) :: (u :: tail).zip (tail ++ [w1]) := by
  simp [listPairs]

/-- Rotating a face `f` (`3 < f.length`) to `rf = rf0.getLastD 0 :: rf0.dropLast`
puts `d` at positions `(1, 2)` and preserves `nextEl` / `prevEl`. -/
theorem u2rotL_face_shape {f : List Nat} {d : Nat × Nat}
    (hd : d ∈ listPairs f) (hn : (listPairs f).Nodup) (h3 : 3 < f.length) :
    let rf0 := u2rotL f ((listPairs f).idxOf d)
    let rf := rf0.getLastD 0 :: rf0.dropLast
    ∃ w1 u : Nat, ∃ tail : List Nat,
      rf = w1 :: d.1 :: d.2 :: u :: tail ∧
      rf.Perm f ∧
      (listPairs rf).Perm (listPairs f) ∧
      (∀ x ∈ listPairs f, nextEl (listPairs rf) x = nextEl (listPairs f) x) ∧
      (∀ x ∈ listPairs f, prevEl (listPairs rf) x = prevEl (listPairs f) x) := by
  intro rf0 rf
  have hlen0 : rf0.length = f.length := u2rotL_length f _
  have hne0 : rf0 ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hrf_eq : rf = u2rotL rf0 (rf0.length - 1) := cons_getLastD_dropLast_eq_u2rotL 0 rf0 hne0
  have hidx_lt : (listPairs f).idxOf d < (listPairs f).length := List.idxOf_lt_length_of_mem hd
  have hidx_le_f : (listPairs f).idxOf d ≤ f.length := by
    rw [listPairs_length] at hidx_lt; omega
  have hlp0 : listPairs rf0 = u2rotL (listPairs f) ((listPairs f).idxOf d) :=
    listPairs_u2rotL f _ hidx_le_f
  have hlp_rf : listPairs rf = u2rotL (listPairs rf0) (rf0.length - 1) := by
    rw [hrf_eq, listPairs_u2rotL rf0 _ (Nat.sub_le _ _)]
  have hhead0 : (listPairs rf0).head? = some d := by
    rw [hlp0]
    unfold u2rotL
    have hdrop_ne : (listPairs f).drop ((listPairs f).idxOf d) ≠ [] := by
      simp only [ne_eq, List.drop_eq_nil_iff, not_le]; exact hidx_lt
    rw [List.head?_append_of_ne_nil _ hdrop_ne, List.head?_drop,
      List.getElem?_eq_getElem hidx_lt, List.getElem_idxOf]
  have hn0 : (listPairs rf0).Nodup := (hlp0 ▸ u2rotL_perm _ _).nodup_iff.mpr hn
  have hlen_lp0 : (listPairs rf0).length = rf0.length := listPairs_length rf0
  have hnext : ∀ x ∈ listPairs f, nextEl (listPairs rf) x = nextEl (listPairs f) x := by
    intro x hx
    rw [hlp_rf,
      nextEl_u2rotL hn0 _ (by omega) ((hlp0 ▸ u2rotL_perm _ _).mem_iff.mpr hx),
      hlp0, nextEl_u2rotL hn _ (le_of_lt hidx_lt) hx]
  have hprev : ∀ x ∈ listPairs f, prevEl (listPairs rf) x = prevEl (listPairs f) x := by
    intro x hx
    rw [hlp_rf,
      prevEl_u2rotL hn0 _ (by omega) ((hlp0 ▸ u2rotL_perm _ _).mem_iff.mpr hx),
      hlp0, prevEl_u2rotL hn _ (le_of_lt hidx_lt) hx]
  have hperm_rf : rf.Perm f := (hrf_eq ▸ u2rotL_perm _ _).trans (u2rotL_perm f _)
  have hperm_lp : (listPairs rf).Perm (listPairs f) := by
    rw [hlp_rf, hlp0]
    exact (u2rotL_perm _ _).trans (u2rotL_perm _ _)
  -- Extract `rf0 = d.1 :: d.2 :: mid`
  rcases hrf0 : rf0 with _ | ⟨a0, _ | ⟨b0, mid⟩⟩
  · rw [hrf0] at hlen0; simp at hlen0; omega
  · rw [hrf0] at hlen0; simp at hlen0; omega
  · rw [hrf0] at hhead0 hlen0
    have hlp_ab : listPairs (a0 :: b0 :: mid) = (a0, b0) :: (b0 :: mid).zip (mid ++ [a0]) := by
      simp [listPairs]
    rw [hlp_ab, List.head?_cons, Option.some.injEq] at hhead0
    have ha0 : a0 = d.1 := congrArg Prod.fst hhead0
    have hb0 : b0 = d.2 := congrArg Prod.snd hhead0
    subst ha0 hb0
    have hmid_len : 2 ≤ mid.length := by simp at hlen0; omega
    have hmid_ne : mid ≠ [] := List.ne_nil_of_length_pos (by omega)
    set w1 := mid.getLast hmid_ne
    have hmid_eq : mid = mid.dropLast ++ [w1] := (List.dropLast_append_getLast hmid_ne).symm
    have hmi_ne : mid.dropLast ≠ [] := by
      apply List.ne_nil_of_length_pos
      rw [List.length_dropLast]; omega
    rcases List.exists_cons_of_ne_nil hmi_ne with ⟨u, tail, hmi_eq⟩
    have hrf_form : rf = w1 :: d.1 :: d.2 :: u :: tail := by
      change rf0.getLastD 0 :: rf0.dropLast = _
      rw [hrf0]
      have hgl : (d.1 :: d.2 :: mid).getLastD 0 = w1 := by
        rw [List.getLastD_cons, List.getLastD_cons, getLastD_eq_getLast_of_ne_nil mid d.2 hmid_ne]
      have hdl : (d.1 :: d.2 :: mid).dropLast = d.1 :: d.2 :: u :: tail := by
        rw [hmid_eq, hmi_eq]
        simp [List.dropLast_cons_of_ne_nil]
      rw [hgl, hdl]
    exact ⟨w1, u, tail, hrf_form, hperm_rf, hperm_lp, hnext, hprev⟩

/-! ## §3 Decomposition of `u2splitFacesAt L d` -/

/-- Split a list `L` at the first face containing `d`. -/
theorem split_at_first_face {L : fgraph ℕ} {d : ℕ × ℕ} (hd : d ∈ listOfDarts L) :
    ∃ L₁ f L₂, L = L₁ ++ f :: L₂ ∧ d ∈ listPairs f ∧
      (∀ l ∈ L₁, d ∉ listPairs l) ∧ findFaceDarts L d = listPairs f := by
  induction L with
  | nil => simp [listOfDarts] at hd
  | cons a rest ih =>
    by_cases hda : d ∈ listPairs a
    · refine ⟨[], a, rest, rfl, hda, ?_, ?_⟩
      · intro _ h; cases h
      · simp [findFaceDarts, hda]
    · have hd' : d ∈ listOfDarts rest := by
        unfold listOfDarts at hd ⊢
        simp only [List.map_cons, List.flatten_cons, List.mem_append] at hd
        exact hd.resolve_left hda
      obtain ⟨L₁, f, L₂, heq, hdm, hnot, hfind⟩ := ih hd'
      refine ⟨a :: L₁, f, L₂, by rw [heq]; rfl, hdm, ?_, ?_⟩
      · intro l hl
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact hda
        · exact hnot l hl'
      · unfold findFaceDarts at hfind ⊢
        simp only [List.find?_cons, decide_eq_false hda]
        exact hfind

/-- `u2splitFacesAt` skips prefix `L₁` when `d` is in none of its faces. -/
theorem u2splitFacesAt_append_skip {L₁ L₂ : fgraph ℕ} {d : ℕ × ℕ}
    (hnot : ∀ l ∈ L₁, d ∉ listPairs l) :
    u2splitFacesAt (L₁ ++ L₂) d = L₁ ++ u2splitFacesAt L₂ d := by
  induction L₁ with
  | nil => rfl
  | cons a rest ih =>
    have hda : d ∉ a.zip (GraphData.rot1 a) := by
      rw [show a.zip (GraphData.rot1 a) = listPairs a from graphData_listPairs_eq a]
      exact hnot a (List.mem_cons_self ..)
    simp only [List.cons_append, u2splitFacesAt, ite_eq_right hda]
    rw [ih (fun l hl => hnot l (List.mem_cons_of_mem _ hl))]

/-- **Exact decomposition of `u2splitFacesAt L d`** under `GoodList L`, `d ∈ listOfDarts L`,
and `3 < (findFaceDarts L d).length`. -/
theorem u2splitFacesAt_decomp {L : fgraph ℕ} (hL : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) (h3 : 3 < (findFaceDarts L d).length) :
    ∃ L₁ f L₂ w1 u tail,
      L = L₁ ++ f :: L₂ ∧
      u2splitFacesAt L d = L₁ ++ [w1, d.1, d.2] :: (w1 :: d.2 :: u :: tail) :: L₂ ∧
      d ∈ listPairs f ∧
      (∀ l ∈ L₁, d ∉ listPairs l) ∧
      findFaceDarts L d = listPairs f ∧
      (w1 :: d.1 :: d.2 :: u :: tail).Perm f ∧
      (listPairs (w1 :: d.1 :: d.2 :: u :: tail)).Perm (listPairs f) ∧
      (∀ x ∈ listPairs f, nextEl (listPairs (w1 :: d.1 :: d.2 :: u :: tail)) x = nextEl (listPairs
        f) x) ∧
      (∀ x ∈ listPairs f, prevEl (listPairs (w1 :: d.1 :: d.2 :: u :: tail)) x = prevEl (listPairs
        f) x) ∧
      prevEl (findFaceDarts L d) d = (w1, d.1) ∧
      fList L d = (d.2, u) ∧
      prevEl (findFaceDarts L d) (w1, d.1) = ((u :: tail).getLast (List.cons_ne_nil u tail), w1) :=
        by
  obtain ⟨L₁, f, L₂, hLeq, hdf, hnot, hfind⟩ := split_at_first_face hd
  have hlen_f : 3 < f.length := by
    rw [hfind, listPairs_length] at h3; exact h3
  have hn_f : (listPairs f).Nodup := by
    have hnod := hL.1
    rw [hLeq] at hnod
    unfold listOfDarts at hnod
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons] at hnod
    exact ((List.nodup_append.mp hnod).2.1 |> List.nodup_append.mp).1
  obtain ⟨w1, u, tail, hrf_eq, hperm_rf, hperm_lp, hnext, hprev⟩ :=
    u2rotL_face_shape hdf hn_f hlen_f
  rw [hrf_eq] at hperm_rf hperm_lp hnext hprev
  have hsplit : u2splitFacesAt L d = L₁ ++ [w1, d.1, d.2] :: (w1 :: d.2 :: u :: tail) :: L₂ := by
    rw [hLeq, u2splitFacesAt_append_skip hnot]
    congr 1
    unfold u2splitFacesAt
    have hprs : f.zip (GraphData.rot1 f) = listPairs f := graphData_listPairs_eq f
    simp only [hprs, ite_eq_left hdf]
    change (if ((u2rotL f ((listPairs f).idxOf d)).getLastD 0 ::
        (u2rotL f ((listPairs f).idxOf d)).dropLast).length ≤ 3 then _ else _) = _
    rw [hrf_eq]
    have hgt3 : ¬((w1 :: d.1 :: d.2 :: u :: tail).length ≤ 3) := by simp
    rw [ite_eq_right hgt3]
    rfl
  have hlp_rf := listPairs_four_plus w1 d.1 d.2 u tail
  have hn_rf : (listPairs (w1 :: d.1 :: d.2 :: u :: tail)).Nodup :=
    hperm_lp.nodup_iff.mpr hn_f
  -- Compute `prevEl (findFaceDarts L d) d = (w1, d.1)`
  have hprev_d : prevEl (findFaceDarts L d) d = (w1, d.1) := by
    rw [hfind, ← hprev d hdf, hlp_rf]
    have hne : (w1, d.1) ≠ d := by
      have h1 := (List.nodup_cons.mp (hlp_rf ▸ hn_rf)).1
      intro h; exact h1 (by rw [h]; exact List.mem_cons_self ..)
    have hd_in : d ∈ (w1, d.1) :: (d.1, d.2) :: (d.2, u) :: (u :: tail).zip (tail ++ [w1]) :=
      List.mem_cons_of_mem _ (List.mem_cons_self ..)
    have hidx : @List.idxOf (ℕ × ℕ) instBEqOfDecidableEq d
        ((w1, d.1) :: (d.1, d.2) :: (d.2, u) :: (u :: tail).zip (tail ++ [w1])) = 1 := by
      rw [@List.idxOf_cons_ne (ℕ × ℕ) instBEqOfDecidableEq _ _ _ _ (by simp [hne]),
        show (d.1, d.2) = d from Prod.eta d]
      simp [List.idxOf_cons_self]
    unfold prevEl
    rw [ite_eq_right (not_not.mpr hd_in), hidx]
    rfl
  -- Compute `fList L d = (d.2, u)`
  have hnext_d : fList L d = (d.2, u) := by
    unfold fList
    rw [hfind, ← hnext d hdf, hlp_rf]
    have hne : (w1, d.1) ≠ d := by
      have h1 := (List.nodup_cons.mp (hlp_rf ▸ hn_rf)).1
      intro h; exact h1 (by rw [h]; exact List.mem_cons_self ..)
    unfold nextEl
    rw [List.idxOf_cons_ne _ hne, show (d.1, d.2) = d from Prod.eta d, List.idxOf_cons_self]
    simp only [List.length_cons, Nat.add_sub_cancel]
    have hne_len : (0 + 1 : Nat) ≠ ((u :: tail).zip (tail ++ [w1])).length + 2 := by omega
    rw [ite_eq_right hne_len]
    rfl
  -- Compute `prevEl (findFaceDarts L d) (w1, d.1) = (last (u :: tail), w1)`
  have hw1v_in : (w1, d.1) ∈ listPairs f :=
    hperm_lp.mem_iff.mp (by rw [hlp_rf]; exact List.mem_cons_self ..)
  have hprev_w1v : prevEl (findFaceDarts L d) (w1, d.1) =
      ((u :: tail).getLast (List.cons_ne_nil u tail), w1) := by
    rw [hfind, ← hprev (w1, d.1) hw1v_in, hlp_rf]
    unfold prevEl
    have hm : (w1, d.1) ∈ (w1, d.1) :: (d.1, d.2) :: (d.2, u) :: (u :: tail).zip (tail ++ [w1]) :=
      List.mem_cons_self ..
    have hidx0 : @List.idxOf (ℕ × ℕ) instBEqOfDecidableEq (w1, d.1)
        ((w1, d.1) :: (d.1, d.2) :: (d.2, u) :: (u :: tail).zip (tail ++ [w1])) = 0 := by
      simp [List.idxOf_cons_self]
    rw [ite_eq_right (not_not.mpr hm), hidx0, ite_eq_left rfl]
    -- `getLastD` of `(w1, d.1) :: (d.1, d.2) :: (d.2, u) :: (u :: tail).zip (tail ++ [w1])`
    have hzip_ne : (u :: tail).zip (tail ++ [w1]) ≠ [] := by
      apply List.ne_nil_of_length_pos
      simp
    have hzip_last : ((u :: tail).zip (tail ++ [w1])).getLast hzip_ne =
        ((u :: tail).getLast (List.cons_ne_nil u tail), w1) := by
      have hlen_z : ((u :: tail).zip (tail ++ [w1])).length = (u :: tail).length := by simp
      rw [List.getLast_eq_getElem, List.getElem_zip]
      congr 1
      · simp [List.getLast_eq_getElem]
      · have hidx : ((u :: tail).zip (tail ++ [w1])).length - 1 = tail.length := by simp
        simp only [hidx, List.getElem_append_right (le_refl tail.length), Nat.sub_self,
          List.getElem_cons_zero]
    rw [List.getLastD_cons, List.getLastD_cons, List.getLastD_cons,
      getLastD_eq_getLast_of_ne_nil _ _ hzip_ne, hzip_last]
  exact ⟨L₁, f, L₂, w1, u, tail, hLeq, hsplit, hdf, hnot, hfind, hperm_rf, hperm_lp,
    hnext, hprev, hprev_d, hnext_d, hprev_w1v⟩

/-! ## §4 Dart permutation, `GoodList`, and `elements` invariance -/

/-- Exact dart permutation of `u2splitFacesAt L d`:
`listOfDarts (u2splitFacesAt L d) ~ (d.2, w1) :: (w1, d.2) :: listOfDarts L`. -/
theorem u2splitFacesAt_darts_perm {L : fgraph ℕ} (hL : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) (h3 : 3 < (findFaceDarts L d).length) :
    let w1 := (prevEl (findFaceDarts L d) d).1
    (listOfDarts (u2splitFacesAt L d)).Perm ((d.2, w1) :: (w1, d.2) :: listOfDarts L) := by
  intro w1
  obtain ⟨L₁, f, L₂, w1', u, tail, hLeq, hsplit, -, -, -, -, hperm_lp, -, -, hprev_d, -, -⟩ :=
    u2splitFacesAt_decomp hL hd h3
  have hw1 : w1 = w1' := by
    change (prevEl (findFaceDarts L d) d).1 = w1'
    rw [hprev_d]
  rw [hw1, hsplit]
  conv_rhs => rw [hLeq]
  unfold listOfDarts
  simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons]
  have hmid : (listPairs [w1', d.1, d.2] ++ listPairs (w1' :: d.2 :: u :: tail)).Perm
      ((d.2, w1') :: (w1', d.2) :: listPairs f) := by
    rw [listPairs_split_tri, listPairs_split_rest]
    have hrf := listPairs_four_plus w1' d.1 d.2 u tail
    set tl := (d.2, u) :: (u :: tail).zip (tail ++ [w1'])
    have hstep2 : ((w1', d.1) :: (d.1, d.2) :: (d.2, w1') :: (w1', d.2) :: tl).Perm
        ((d.2, w1') :: (w1', d.2) :: (w1', d.1) :: (d.1, d.2) :: tl) := by
      have p1 : ((w1', d.1) :: (d.1, d.2) :: (d.2, w1') :: (w1', d.2) :: tl).Perm
          ((d.2, w1') :: (w1', d.1) :: (d.1, d.2) :: (w1', d.2) :: tl) := by
        exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
      have p2 : ((w1', d.1) :: (d.1, d.2) :: (w1', d.2) :: tl).Perm
          ((w1', d.2) :: (w1', d.1) :: (d.1, d.2) :: tl) := by
        exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
      exact p1.trans (List.Perm.cons _ p2)
    have hsub : ((d.2, w1') :: (w1', d.2) :: (w1', d.1) :: (d.1, d.2) :: tl).Perm
        ((d.2, w1') :: (w1', d.2) :: listPairs f) :=
      List.Perm.cons _ (List.Perm.cons _ (hrf ▸ hperm_lp))
    simpa only [List.cons_append, List.nil_append] using hstep2.trans hsub
  -- Combine `L₁ ++ (f₁ ++ f₂) ++ L₂ ~ (d.2, w1') :: (w1', d.2) :: (L₁ ++ f ++ L₂)`
  have hp1 : ((L₁.map listPairs).flatten ++
        ((listPairs [w1', d.1, d.2] ++ listPairs (w1' :: d.2 :: u :: tail)) ++
          (L₂.map listPairs).flatten)).Perm
      ((L₁.map listPairs).flatten ++
        (((d.2, w1') :: (w1', d.2) :: listPairs f) ++ (L₂.map listPairs).flatten)) :=
    List.Perm.append_left _ (List.Perm.append_right _ hmid)
  have hp2 : ((L₁.map listPairs).flatten ++
        (((d.2, w1') :: (w1', d.2) :: listPairs f) ++ (L₂.map listPairs).flatten)).Perm
      ((d.2, w1') :: (w1', d.2) ::
        ((L₁.map listPairs).flatten ++ (listPairs f ++ (L₂.map listPairs).flatten))) := by
    simp only [List.cons_append]
    exact List.perm_middle.trans (List.Perm.cons _ List.perm_middle)
  rw [← List.append_assoc (listPairs [w1', d.1, d.2])]
  exact hp1.trans hp2

/-- **`GoodList` preservation under `u2splitFacesAt`**: given `(d.2, w1) ∉ listOfDarts L`
and `d.2 ≠ w1` (both supplied geometrically by `SplitFan.fs_diag_not_in_dart` and
`SIGMA_FAN`), `u2splitFacesAt L d` is a `GoodList`. -/
theorem u2splitFacesAt_goodList {L : fgraph ℕ} (hL : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) (h3 : 3 < (findFaceDarts L d).length)
    (hnotmem : (d.2, (prevEl (findFaceDarts L d) d).1) ∉ listOfDarts L)
    (hne : d.2 ≠ (prevEl (findFaceDarts L d) d).1) :
    GoodList (u2splitFacesAt L d) := by
  set w1 := (prevEl (findFaceDarts L d) d).1 with hw1
  have hperm := u2splitFacesAt_darts_perm hL hd h3
  have hnotmem2 : (w1, d.2) ∉ listOfDarts L := fun h => hnotmem (hL.2.2 (w1, d.2) h)
  have hne_pair : (d.2, w1) ≠ (w1, d.2) := fun h => hne (congrArg Prod.fst h)
  refine ⟨?_, ?_, ?_⟩
  · -- Nodup
    rw [hperm.nodup_iff]
    exact List.nodup_cons.mpr ⟨by
      intro hm
      rcases List.mem_cons.mp hm with h1 | h2
      · exact hne_pair h1
      · exact hnotmem h2,
      List.nodup_cons.mpr ⟨hnotmem2, hL.1⟩⟩
  · -- Non-empty faces
    obtain ⟨L₁, f, L₂, w1', u, tail, hLeq, hsplit, -⟩ := u2splitFacesAt_decomp hL hd h3
    rw [hsplit]
    intro l hl
    simp only [List.mem_append, List.mem_cons] at hl
    rcases hl with hl1 | rfl | rfl | hl2
    · exact hL.2.1 l (by rw [hLeq]; exact List.mem_append_left _ hl1)
    · exact List.cons_ne_nil _ _
    · exact List.cons_ne_nil _ _
    · exact hL.2.1 l (by rw [hLeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hl2))
  · -- eList symmetry
    intro x hx
    rw [hperm.mem_iff] at hx ⊢
    simp only [List.mem_cons] at hx ⊢
    rcases hx with rfl | rfl | hxL
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hL.2.2 x hxL))

/-- Exact vertex membership invariance: `u2splitFacesAt L d` has the exact same vertices as `L`. -/
theorem u2splitFacesAt_mem_flatten {L : fgraph ℕ} (hL : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) (h3 : 3 < (findFaceDarts L d).length) (x : ℕ) :
    x ∈ (u2splitFacesAt L d).flatten ↔ x ∈ L.flatten := by
  obtain ⟨L₁, f, L₂, w1, u, tail, hLeq, hsplit, -, -, -, hperm_rf, -⟩ :=
    u2splitFacesAt_decomp hL hd h3
  rw [hsplit, hLeq]
  simp only [List.flatten_append, List.flatten_cons, List.mem_append]
  have hmid : x ∈ [w1, d.1, d.2] ∨ x ∈ (w1 :: d.2 :: u :: tail) ↔ x ∈ f := by
    rw [← hperm_rf.mem_iff]
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    tauto
  tauto

/-- `elementsOfList (u2splitFacesAt L d) = elementsOfList L`. -/
theorem u2splitFacesAt_elementsOfList_eq {L : fgraph ℕ} (hL : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) (h3 : 3 < (findFaceDarts L d).length) :
    elementsOfList (u2splitFacesAt L d) = elementsOfList L := by
  ext x
  simp only [elementsOfList, listOfElements, Set.mem_ofPred_eq, List.mem_eraseDups]
  exact u2splitFacesAt_mem_flatten hL hd h3 x

/-- `GraphData.elements ⟨u2splitFacesAt L d⟩` is a permutation of `GraphData.elements ⟨L⟩`. -/
theorem u2splitFacesAt_elements_perm {L : fgraph ℕ} (hL : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) (h3 : 3 < (findFaceDarts L d).length) :
    (GraphData.elements ⟨u2splitFacesAt L d⟩).Perm (GraphData.elements ⟨L⟩) := by
  -- Both lists are `Nodup` and have the exact same membership (`Point.mem_elements` +
  -- `u2splitFacesAt_mem_flatten`).
  have hmem_go : ∀ ys : List ℕ, ∀ z, z ∈ GraphData.elements.go ys ↔ z ∈ ys := by
    intro ys
    induction ys with
    | nil => intro z; simp [GraphData.elements.go]
    | cons b s ihs =>
      intro z; unfold GraphData.elements.go
      by_cases hb : b ∈ s
      · simp only [ite_eq_left hb, ihs, List.mem_cons]
        exact ⟨Or.inr, fun h => h.elim (fun hzb => hzb ▸ hb) id⟩
      · simp only [ite_eq_right hb, List.mem_cons, ihs]
  have hnod_go : ∀ xs : List ℕ, (GraphData.elements.go xs).Nodup := by
    intro xs
    induction xs with
    | nil => simp [GraphData.elements.go]
    | cons a t ih =>
      unfold GraphData.elements.go
      by_cases h : a ∈ t
      · simp only [ite_eq_left h]; exact ih
      · simp only [ite_eq_right h]
        exact List.nodup_cons.mpr ⟨fun hm => h ((hmem_go t a).mp hm), ih⟩
  have hnod1 : (GraphData.elements ⟨u2splitFacesAt L d⟩).Nodup := hnod_go _
  have hnod2 : (GraphData.elements ⟨L⟩).Nodup := hnod_go _
  refine (List.perm_ext_iff_of_nodup hnod1 hnod2).mpr (fun x => ?_)
  rw [Point.mem_elements, Point.mem_elements]
  exact u2splitFacesAt_mem_flatten hL hd h3 x

/-! ## §5 Exact 5-case `fList` formula on `u2splitFacesAt L d` -/

/-- For a `Nodup` list `L` of dart-disjoint faces, `findFaceDarts` on a dart of face `g ∈ L` returns
`listPairs g`. -/
private theorem findFaceDarts_of_mem_good {L : fgraph ℕ} (hL : GoodList L) {g : List ℕ}
    (hg : g ∈ L) {x : ℕ × ℕ} (hx : x ∈ listPairs g) :
    findFaceDarts L x = listPairs g := by
  exact Kepler.Text.TameLp.findFaceDarts_eq_of_mem hL.1 hg hx

private theorem splitTriangle_succ {L : fgraph ℕ} (hL' : GoodList L) {f₁ : List ℕ}
    (hf₁_mem : f₁ ∈ L) {w1' : ℕ} {d : ℕ × ℕ}
    (hf₁_lp : listPairs f₁ = [(w1', d.1), (d.1, d.2), (d.2, w1')])
    (hnod_f₁ : (listPairs f₁).Nodup) :
    fList L d = (d.2, w1') ∧ fList L (d.2, w1') = (w1', d.1) := by
  -- Distinctness of darts in `f₁`
  have hne_w1v_d : (w1', d.1) ≠ d := by
    rw [hf₁_lp] at hnod_f₁
    have h1 := (List.nodup_cons.mp hnod_f₁).1
    intro h; exact h1 (by rw [h]; exact List.mem_cons_self ..)
  have hne_w1v_ww1 : (w1', d.1) ≠ (d.2, w1') := by
    rw [hf₁_lp] at hnod_f₁
    have h1 := (List.nodup_cons.mp hnod_f₁).1
    intro h; exact h1 (by rw [h]; simp)
  have hne_d_ww1 : d ≠ (d.2, w1') := by
    rw [hf₁_lp] at hnod_f₁
    have h2 := (List.nodup_cons.mp (List.nodup_cons.mp hnod_f₁).2).1
    intro h
    have h' : (d.1, d.2) = (d.2, w1') := (Prod.eta d).trans h
    exact h2 (List.mem_singleton.mpr h')
  -- Case 1: `fList L d = (d.2, w1')`
  have hc1 : fList L d = (d.2, w1') := by
    unfold fList
    rw [findFaceDarts_of_mem_good hL' hf₁_mem (by rw [hf₁_lp, ← Prod.eta d]; simp), hf₁_lp]
    unfold nextEl
    rw [List.idxOf_cons_ne _ hne_w1v_d, show (d.1, d.2) = d from Prod.eta d, List.idxOf_cons_self]
    rfl
  -- Case 2: `fList L (d.2, w1') = (w1', d.1)`
  have hc2 : fList L (d.2, w1') = (w1', d.1) := by
    unfold fList
    rw [findFaceDarts_of_mem_good hL' hf₁_mem (by rw [hf₁_lp]; simp), hf₁_lp]
    unfold nextEl
    rw [List.idxOf_cons_ne _ hne_w1v_ww1,
      show (d.1, d.2) = d from Prod.eta d, List.idxOf_cons_ne _ hne_d_ww1,
      List.idxOf_cons_self]
    rfl
  exact ⟨hc1, hc2⟩

private theorem u2splitFacesAt_fList_hidx_lt_last {L : fgraph ℕ} {d : ℕ × ℕ} :
    let w1 : ℕ := (prevEl (findFaceDarts L d) d).1
    let d_prev2 : ℕ × ℕ := prevEl (findFaceDarts L d) (w1, d.1)
    ∀ (w1' : ℕ),
    ∀ (u : ℕ),
    ∀ (tail : List ℕ),
    ∀ (_hprev_d : prevEl (findFaceDarts L d) d = (w1', d.1)),
    ∀ (_hprev_w1v : prevEl (findFaceDarts L d) (w1', d.1) =
          ((u :: tail).getLast (List.cons_ne_nil u tail), w1')),
    ∀ (_hw1 : w1 = w1'),
    ∀ (_hd_prev2_eq : d_prev2 = ((u :: tail).getLast (List.cons_ne_nil u tail), w1')),
    ∀ (_hzip_ne : (u :: tail).zip (tail ++ [w1']) ≠ []),
    ∀ (x : ℕ × ℕ),
    ∀ (_hx_dp2 : x ≠ d_prev2),
    let tl : List (ℕ × ℕ) := (d.2, u) :: (u :: tail).zip (tail ++ [w1'])
    ∀ (_hx_tl : x ∈ tl),
    List.idxOf x tl < tl.length - 1 := by
  intro w1 d_prev2 w1' u tail hprev_d hprev_w1v hw1 hd_prev2_eq hzip_ne x hx_dp2 tl hx_tl
  have hlt_tl : tl.idxOf x < tl.length := List.idxOf_lt_length_of_mem hx_tl
  have hne_last : tl.idxOf x ≠ tl.length - 1 := by
    intro heq
    have hget : tl[tl.length - 1]'(by simp [tl]) = x := by
      have hcongr : ∀ {i j : Nat} (hi : i < tl.length) (hj : j < tl.length),
          i = j → tl[i] = tl[j] := by
        intro i j hi hj h; subst h; rfl
      exact (hcongr (by simp [tl]) hlt_tl heq.symm).trans (List.getElem_idxOf hlt_tl)
    have hlast_tl : tl[tl.length - 1]'(by simp [tl]) = d_prev2 := by
      rw [← List.getLast_eq_getElem (h := List.cons_ne_nil _ _)]
      have : tl.getLast (List.cons_ne_nil _ _) =
          ((u :: tail).zip (tail ++ [w1'])).getLast hzip_ne :=
        List.getLast_cons hzip_ne
      rw [this, hd_prev2_eq, List.getLast_eq_getElem, List.getElem_zip]
      congr 1
      · simp [List.getLast_eq_getElem]
      · have hidx : ((u :: tail).zip (tail ++ [w1'])).length - 1 = tail.length := by simp
        simp only [hidx, List.getElem_append_right (le_refl tail.length), Nat.sub_self,
          List.getElem_cons_zero]
    exact hx_dp2 (hget.symm.trans hlast_tl)
  omega

/-- **Exact 5-case `fList` formula on `u2splitFacesAt L d`**: matches
`SplitFan.f_split_fan_face` (`LpGeoSplitFanFSplit.lean:266`) dart-for-dart! -/
theorem u2splitFacesAt_fList {L : fgraph ℕ} (hL : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) (h3 : 3 < (findFaceDarts L d).length)
    (hnotmem : (d.2, (prevEl (findFaceDarts L d) d).1) ∉ listOfDarts L)
    (hne : d.2 ≠ (prevEl (findFaceDarts L d) d).1) :
    let w1 := (prevEl (findFaceDarts L d) d).1
    let d_prev2 := prevEl (findFaceDarts L d) (w1, d.1)
    let L' := u2splitFacesAt L d
    fList L' d = (d.2, w1) ∧
    fList L' (d.2, w1) = (w1, d.1) ∧
    fList L' (w1, d.2) = fList L d ∧
    fList L' d_prev2 = (w1, d.2) ∧
    (∀ x ∈ listOfDarts L', x ≠ d → x ≠ (d.2, w1) → x ≠ (w1, d.2) → x ≠ d_prev2 →
      fList L' x = fList L x) := by
  intro w1 d_prev2 L'
  have hL' : GoodList L' := u2splitFacesAt_goodList hL hd h3 hnotmem hne
  obtain ⟨L₁, f, L₂, w1', u, tail, hLeq, hsplit, hdf, hnot, hfind, hperm_rf, hperm_lp,
    hnext_f, hprev_f, hprev_d, hnext_d, hprev_w1v⟩ := u2splitFacesAt_decomp hL hd h3
  have hw1 : w1 = w1' := by
    change (prevEl (findFaceDarts L d) d).1 = w1'
    rw [hprev_d]
  have hd_prev2_eq : d_prev2 = ((u :: tail).getLast (List.cons_ne_nil u tail), w1') := by
    change prevEl (findFaceDarts L d) (w1, d.1) = _
    rw [hw1, hprev_w1v]
  set f₁ : List ℕ := [w1', d.1, d.2]
  set f₂ : List ℕ := w1' :: d.2 :: u :: tail
  have hf₁_mem : f₁ ∈ L' := by dsimp only [L']; rw [hsplit]; simp [f₁]
  have hf₂_mem : f₂ ∈ L' := by dsimp only [L']; rw [hsplit]; simp [f₂]
  have hf₁_lp : listPairs f₁ = [(w1', d.1), (d.1, d.2), (d.2, w1')] := rfl
  have hf₂_lp : listPairs f₂ = (w1', d.2) :: (d.2, u) :: (u :: tail).zip (tail ++ [w1']) :=
    listPairs_split_rest w1' d.2 u tail
  have hrf_lp := listPairs_four_plus w1' d.1 d.2 u tail
  have hnod_f₁ : (listPairs f₁).Nodup := by
    have hnod : (listOfDarts (u2splitFacesAt L d)).Nodup := hL'.1
    rw [hsplit] at hnod; unfold listOfDarts at hnod
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons] at hnod
    exact ((List.nodup_append.mp hnod).2.1 |> List.nodup_append.mp).1
  have hnod_f₂ : (listPairs f₂).Nodup := by
    have hnod : (listOfDarts (u2splitFacesAt L d)).Nodup := hL'.1
    rw [hsplit] at hnod; unfold listOfDarts at hnod
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons] at hnod
    exact (((List.nodup_append.mp hnod).2.1 |> List.nodup_append.mp).2.1 |> List.nodup_append.mp).1
  have ⟨hc1, hc2⟩ := splitTriangle_succ hL' hf₁_mem hf₁_lp hnod_f₁
  rw [← hw1] at hc1 hc2
  -- Case 3: `fList L' (w1, d.2) = fList L d`
  have hc3 : fList L' (w1, d.2) = fList L d := by
    rw [hw1, hnext_d]
    unfold fList
    rw [findFaceDarts_of_mem_good hL' hf₂_mem (by rw [hf₂_lp]; simp), hf₂_lp]
    unfold nextEl
    rw [List.idxOf_cons_self]
    simp only [List.length_cons, Nat.add_sub_cancel]
    have hne0 : (0 : Nat) ≠ ((u :: tail).zip (tail ++ [w1'])).length + 1 := by omega
    rw [ite_eq_right hne0]
    rfl
  -- Case 4: `fList L' d_prev2 = (w1, d.2)`
  have hzip_ne : (u :: tail).zip (tail ++ [w1']) ≠ [] :=
    List.ne_nil_of_length_pos (by simp)
  have hdp2_mem_zip : d_prev2 ∈ (u :: tail).zip (tail ++ [w1']) := by
    rw [hd_prev2_eq]
    have hlast_eq : ((u :: tail).zip (tail ++ [w1'])).getLast hzip_ne =
        ((u :: tail).getLast (List.cons_ne_nil u tail), w1') := by
      rw [List.getLast_eq_getElem, List.getElem_zip]
      congr 1
      · simp [List.getLast_eq_getElem]
      · have hidx : ((u :: tail).zip (tail ++ [w1'])).length - 1 = tail.length := by simp
        simp only [hidx, List.getElem_append_right (le_refl tail.length), Nat.sub_self,
          List.getElem_cons_zero]
    rw [← hlast_eq]
    exact List.getLast_mem hzip_ne
  have hdp2_idx_zip : ((u :: tail).zip (tail ++ [w1'])).idxOf d_prev2 =
      ((u :: tail).zip (tail ++ [w1'])).length - 1 := by
    have hnod_zip : ((u :: tail).zip (tail ++ [w1'])).Nodup := by
      rw [hf₂_lp] at hnod_f₂
      exact (List.nodup_cons.mp (List.nodup_cons.mp hnod_f₂).2).2
    have hlt : ((u :: tail).zip (tail ++ [w1'])).length - 1 <
        ((u :: tail).zip (tail ++ [w1'])).length := by simp
    have hget : ((u :: tail).zip (tail ++ [w1']))[((u :: tail).zip (tail ++ [w1'])).length - 1] =
        d_prev2 := by
      rw [← List.getLast_eq_getElem (h := hzip_ne), hd_prev2_eq]
      rw [List.getLast_eq_getElem, List.getElem_zip]
      congr 1
      · simp [List.getLast_eq_getElem]
      · have hidx : ((u :: tail).zip (tail ++ [w1'])).length - 1 = tail.length := by simp
        simp only [hidx, List.getElem_append_right (le_refl tail.length), Nat.sub_self,
          List.getElem_cons_zero]
    rw [← hget]
    exact List.Nodup.idxOf_getElem hnod_zip _ hlt
  have hc4 : fList L' d_prev2 = (w1, d.2) := by
    rw [hw1]
    unfold fList
    rw [findFaceDarts_of_mem_good hL' hf₂_mem (by rw [hf₂_lp]; simp [hdp2_mem_zip]), hf₂_lp]
    have hne1 : (w1', d.2) ≠ d_prev2 := by
      rw [hf₂_lp] at hnod_f₂
      have h1 := (List.nodup_cons.mp hnod_f₂).1
      intro h; exact h1 (by rw [h]; simp [hdp2_mem_zip])
    have hne2 : (d.2, u) ≠ d_prev2 := by
      rw [hf₂_lp] at hnod_f₂
      have h2 := (List.nodup_cons.mp (List.nodup_cons.mp hnod_f₂).2).1
      intro h; exact h2 (by rw [h]; exact hdp2_mem_zip)
    unfold nextEl
    rw [List.idxOf_cons_ne _ hne1, List.idxOf_cons_ne _ hne2, hdp2_idx_zip]
    have hlen_pos : 0 < ((u :: tail).zip (tail ++ [w1'])).length := by simp
    have heq_len : ((u :: tail).zip (tail ++ [w1'])).length - 1 + 1 + 1 =
        ((w1', d.2) :: (d.2, u) :: (u :: tail).zip (tail ++ [w1'])).length - 1 := by
      simp
    rw [ite_eq_left heq_len]
    rfl
  -- Case 5: all other darts `x ∈ listOfDarts L'`
  refine ⟨hc1, hc2, hc3, hc4, ?_⟩
  intro x hx hx_d hx_ww1 hx_w1w hx_dp2
  -- Locate which face of `L'` contains `x`
  have hmem_faces : ∃ g ∈ L', x ∈ listPairs g := by
    unfold listOfDarts at hx
    rcases List.mem_flatten.mp hx with ⟨s, hs, hxs⟩
    rcases List.mem_map.mp hs with ⟨g, hg, rfl⟩
    exact ⟨g, hg, hxs⟩
  obtain ⟨g, hg, hxg⟩ := hmem_faces
  have hg' : g ∈ L₁ ++ f₁ :: f₂ :: L₂ := by rwa [← hsplit]
  simp only [List.mem_append, List.mem_cons] at hg'
  rcases hg' with hg1 | rfl | rfl | hg2
  · -- Face in `L₁` (untouched!)
    have hgL : g ∈ L := by rw [hLeq]; exact List.mem_append_left _ hg1
    have hgL' : g ∈ L' := by dsimp only [L']; rw [hsplit]; exact List.mem_append_left _ hg1
    unfold fList
    rw [findFaceDarts_of_mem_good hL' hgL' hxg, findFaceDarts_of_mem_good hL hgL hxg]
  · -- Face `f₁ = [w1', d.1, d.2]`: since `x ≠ d` and `x ≠ (d.2, w1')`, must be `x = (w1', d.1)`!
    have hxg1 : x ∈ [(w1', d.1), (d.1, d.2), (d.2, w1')] := hxg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hxg1
    rcases hxg1 with rfl | rfl | rfl
    · -- `x = (w1', d.1)`: `fList L' (w1', d.1) = (d.1, d.2) = d = fList L (w1', d.1)`!
      have hfL' : fList L' (w1', d.1) = d := by
        unfold fList
        rw [findFaceDarts_of_mem_good hL' hf₁_mem (by rw [hf₁_lp]; simp), hf₁_lp]
        unfold nextEl; rw [List.idxOf_cons_self]; exact Prod.eta d
      have hw1v_in_f : (w1', d.1) ∈ listPairs f :=
        hperm_lp.mem_iff.mp (by rw [hrf_lp]; exact List.mem_cons_self ..)
      have hfL : fList L (w1', d.1) = d := by
        unfold fList
        rw [findFaceDarts_of_mem_good hL (by rw [hLeq]; simp) hw1v_in_f,
          ← hnext_f (w1', d.1) hw1v_in_f, hrf_lp]
        unfold nextEl; rw [List.idxOf_cons_self]
        simp only [List.length_cons, Nat.add_sub_cancel]
        have hne0 : (0 : Nat) ≠ ((u :: tail).zip (tail ++ [w1'])).length + 2 := by omega
        rw [ite_eq_right hne0]
        exact Prod.eta d
      rw [hfL', hfL]
    · exact absurd (Prod.eta d) hx_d
    · exact absurd hw1.symm (fun h => hx_ww1 (by rw [h]))
  · -- In the other split face, `x` is neither the first dart nor the predecessor.
    have hxg2 : x ∈ (w1', d.2) :: (d.2, u) :: (u :: tail).zip (tail ++ [w1']) := by
      rwa [← hf₂_lp]
    rcases List.mem_cons.mp hxg2 with rfl | hx_tl
    · exact absurd hw1.symm (fun h => hx_w1w (by rw [h]))
    · set tl := (d.2, u) :: (u :: tail).zip (tail ++ [w1'])
      have hx_in_f : x ∈ listPairs f :=
        hperm_lp.mem_iff.mp (by rw [hrf_lp]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          hx_tl))
      have hne_w1w : (w1', d.2) ≠ x := by
        intro h; exact hx_w1w (by rw [hw1, h])
      have hne_w1v : (w1', d.1) ≠ x := by
        have hnod_rf : (listPairs (w1' :: d.1 :: d.2 :: u :: tail)).Nodup :=
          hperm_lp.nodup_iff.mpr (by
            have hnod := hL.1; rw [hLeq] at hnod; unfold listOfDarts at hnod
            simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons]
              at hnod
            exact ((List.nodup_append.mp hnod).2.1 |> List.nodup_append.mp).1)
        rw [hrf_lp] at hnod_rf
        intro h
        exact (List.nodup_cons.mp hnod_rf).1 (by
          rw [h]
          exact List.mem_cons_of_mem _ hx_tl)
      have hne_vw : (d.1, d.2) ≠ x := by
        intro h; exact hx_d (by rw [← Prod.eta d, h])
      -- Neither in `f₂` nor in `rf` is `x` the last element (because `x ≠ d_prev2`!)
      have hidx_lt_last : tl.idxOf x < tl.length - 1 := by
        exact u2splitFacesAt_fList_hidx_lt_last w1' u tail hprev_d hprev_w1v hw1 hd_prev2_eq
          hzip_ne x hx_dp2 hx_tl
      -- Compute `fList L' x` via `f₂ = (w1', d.2) :: tl` and `fList L x` via `rf = (w1', d.1) ::
      -- (d.1, d.2) :: tl`
      unfold fList
      rw [findFaceDarts_of_mem_good hL' hf₂_mem hxg, hf₂_lp,
        findFaceDarts_of_mem_good hL (by rw [hLeq]; simp) hx_in_f,
        ← hnext_f x hx_in_f, hrf_lp]
      change nextEl ((w1', d.2) :: tl) x = nextEl ((w1', d.1) :: (d.1, d.2) :: tl) x
      unfold nextEl
      rw [List.idxOf_cons_ne _ hne_w1w, List.idxOf_cons_ne _ hne_w1v, List.idxOf_cons_ne _ hne_vw]
      simp only [List.length_cons, Nat.add_sub_cancel]
      have hcA : tl.idxOf x + 1 ≠ tl.length := by omega
      have hcB : tl.idxOf x + 1 + 1 ≠ tl.length + 1 := by omega
      rw [ite_eq_right hcA, ite_eq_right hcB]
      rfl
  · -- Face in `L₂` (untouched!)
    have hgL : g ∈ L := by rw [hLeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hg2)
    have hgL' : g ∈ L' := by
      dsimp only [L']; rw [hsplit]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg2))
    unfold fList
    rw [findFaceDarts_of_mem_good hL' hgL' hxg, findFaceDarts_of_mem_good hL hgL hxg]


end Kepler.Text.LP.GeoCore.SplitListComb
end
