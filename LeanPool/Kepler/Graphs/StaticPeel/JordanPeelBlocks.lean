/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: JordanPeelIntervals, JordanPeelBlocks
module

public import LeanPool.Kepler.Graphs.StaticPeel.JordanPeelTopo

/-! ### Section: `JordanPeelIntervals` -/

@[expose] public section

section

namespace Kepler.Text.Tame.Static

open Kepler.Assembly (listPairs)
open Kepler.Graphs.StaticCert

private theorem getElem_eq_of_eqI {α : Type*} {l : List α} {a b : ℕ} (ha : a < l.length)
    (hb : b < l.length) (h : a = b) : l[a]'ha = l[b]'hb := by
  subst h; rfl

/-! ## §1 `arcSlice`, `freshRange` & `validPeelSpecsAux` Lemmas -/

theorem arcSlice_length {C : List ℕ} {iStart iEnd : ℕ}
    (h1 : iStart ≤ iEnd) (h2 : iEnd ≤ C.length) (hne : C ≠ []) :
    (arcSlice C iStart iEnd).length = iEnd - iStart + 1 := by
  unfold arcSlice
  have hpos : 0 < C.length := List.length_pos_iff_ne_nil.mpr hne
  have hlt1 : (C ++ C.take 1).length = C.length + 1 := by
    rw [List.length_append, List.length_take_of_le (by omega)]
  rw [List.length_take_of_le (by rw [List.length_drop, hlt1]; omega)]

theorem arcSlice_getElem {C : List ℕ} {iStart iEnd t : ℕ}
    (h1 : iStart ≤ iEnd) (h2 : iEnd ≤ C.length) (hne : C ≠ [])
    (ht : t < (arcSlice C iStart iEnd).length) :
    (arcSlice C iStart iEnd)[t]'ht =
      C[(iStart + t) % C.length]'(Nat.mod_lt _ (List.length_pos_iff_ne_nil.mpr hne)) := by
  have hpos : 0 < C.length := List.length_pos_iff_ne_nil.mpr hne
  have hlen := arcSlice_length h1 h2 hne
  have ht' : t ≤ iEnd - iStart := by omega
  simp only [arcSlice, List.getElem_take, List.getElem_drop]
  by_cases hlt : iStart + t < C.length
  · rw [List.getElem_append_left hlt]
    exact getElem_eq_of_eqI hlt _ (Nat.mod_eq_of_lt hlt).symm
  · have heq : iStart + t = C.length := by omega
    rw [List.getElem_append_right (by omega), List.getElem_take]
    exact getElem_eq_of_eqI _ _ (by rw [heq, Nat.sub_self, Nat.mod_self])

theorem arcSlice_map {C : List ℕ} {φ : ℕ → ℕ} {iStart iEnd : ℕ} :
    (arcSlice C iStart iEnd).map φ = arcSlice (C.map φ) iStart iEnd := by
  unfold arcSlice
  have htake : (C.map φ).take 1 = (C.take 1).map φ := by cases C <;> simp
  rw [htake, ← List.map_append, ← List.map_drop, ← List.map_take]

theorem mem_validPeelSpecsAux {maxFace maxVerts : ℕ} {P : PeelState} {C : List ℕ} {m : ℕ} :
    ∀ (fuel lastCi curLen curFresh : ℕ) (sp : PeelSpec),
      sp.contacts.length < fuel →
      lastCi < m →
      curLen ≤ maxFace →
      P.nv + curFresh ≤ maxVerts →
      (∀ (i : ℕ) (hi : i < sp.contacts.length),
        let prevCi := if _h0 : i = 0 then lastCi else (sp.contacts[i - 1]'(by omega)).1
        let cur := sp.contacts[i]'hi
        prevCi < cur.1 ∧ cur.1 < m ∧
        (cur.2 = 0 → prevCi + 1 < cur.1 → hasEdge P (C.getD prevCi 0) (C.getD cur.1 0) = false)) →
      let lastC := if hne : sp.contacts = [] then lastCi else (sp.contacts.getLast hne).1
      let totFresh := (sp.contacts.map Prod.snd).sum + sp.pClose
      let totLen := curLen + sp.contacts.length + totFresh
      3 ≤ totLen ∧ totLen ≤ maxFace ∧ P.nv + curFresh + totFresh ≤ maxVerts ∧
      (sp.pClose = 0 → lastC + 1 < m → hasEdge P (C.getD lastC 0) (C.getD 0 0) = false) →
      sp ∈ validPeelSpecsAux maxFace maxVerts P C m fuel lastCi curLen curFresh := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hlt; omega
  | succ fuel ih =>
    intro lastCi curLen curFresh sp hfuel hlast hlen hnv hcontacts lastC totFresh totLen hclose
    unfold validPeelSpecsAux
    rcases sp with ⟨cs, pClose⟩
    cases cs with
    | nil =>
      apply List.mem_append_left
      dsimp only [lastC, totFresh, totLen] at hclose
      simp only [List.map_nil, List.sum_nil, Nat.zero_add, List.length_nil, Nat.add_zero,
        ↓reduceDIte] at hclose
      obtain ⟨h3, hmaxF, hmaxV, hnoE⟩ := hclose
      have hcond_nil : (decide (curLen ≤ maxFace) && decide (P.nv + curFresh ≤ maxVerts)) = true :=
        by
        simp [hlen, hnv]
      rw [ite_eq_left_iff.mpr fun h => absurd hcond_nil h]
      set minP := if curLen < 3 then 3 - curLen else 0
      set remF := maxFace - curLen
      set remV := maxVerts - (P.nv + curFresh)
      set maxP := if remF ≤ remV then remF else remV
      have hmin_le : minP ≤ pClose := by dsimp only [minP]; split <;> omega
      have hle_max : pClose ≤ maxP := by dsimp only [maxP, remF, remV]; split <;> omega
      have hminmax : minP ≤ maxP := by omega
      rw [ite_eq_left_iff.mpr fun h => absurd hminmax h]
      rw [List.mem_filterMap]
      refine ⟨pClose - minP, List.mem_range.mpr (by omega), ?_⟩
      have hp_eq : minP + (pClose - minP) = pClose := by omega
      rw [hp_eq]
      have hcond : (pClose == 0 && decide (lastCi + 1 < m) &&
          hasEdge P (C.getD lastCi 0) (C.getD 0 0)) = false := by
        cases hp0 : (pClose == 0)
        · simp
        · cases hltm : decide (lastCi + 1 < m)
          · simp
          · simp only [Bool.true_and]
            exact hnoE (beq_iff_eq.mp hp0) (of_decide_eq_true hltm)
      dsimp only; rw [hcond]; rfl
    | cons hd tl =>
      apply List.mem_append_right
      rcases hd with ⟨nextCi, p⟩
      have hhd := hcontacts 0 (by simp)
      simp only [List.getElem_cons_zero, ↓reduceDIte] at hhd
      obtain ⟨hprev_lt, hnext_lt, hnoE_hd⟩ := hhd
      dsimp only [lastC, totFresh, totLen] at hclose
      simp only [List.length_cons, List.map_cons, List.sum_cons] at hclose
      obtain ⟨h3, hmaxF, hmaxV, hnoE_cl⟩ := hclose
      have hcond_top : (decide (curLen + 1 ≤ maxFace) && decide (P.nv + curFresh ≤ maxVerts) &&
          decide (lastCi + 1 < m)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      simp only [hcond_top, ↓reduceIte]
      rw [List.mem_flatMap]
      refine ⟨nextCi - (lastCi + 1), List.mem_range.mpr (by omega), ?_⟩
      have hnci_eq : lastCi + 1 + (nextCi - (lastCi + 1)) = nextCi := by omega
      rw [hnci_eq, List.mem_flatMap]
      set remF2 := maxFace - (curLen + 1)
      set remV2 := maxVerts - (P.nv + curFresh)
      set maxP2 := if remF2 ≤ remV2 then remF2 else remV2
      have hp_le : p ≤ maxP2 := by dsimp only [maxP2, remF2, remV2]; split <;> omega
      refine ⟨p, List.mem_range.mpr (by omega), ?_⟩
      have hcond_e : (p == 0 && decide (lastCi + 1 < nextCi) &&
          hasEdge P (C.getD lastCi 0) (C.getD nextCi 0)) = false := by
        cases hp0 : (p == 0)
        · simp
        · cases hltn : decide (lastCi + 1 < nextCi)
          · simp
          · simp only [Bool.true_and]
            exact hnoE_hd (beq_iff_eq.mp hp0) (of_decide_eq_true hltn)
      rw [show (p == 0 && decide (lastCi + 1 < nextCi) &&
          hasEdge P (C.getD lastCi 0) (C.getD nextCi 0)) = false from hcond_e]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_map]
      refine ⟨⟨tl, pClose⟩, ?_, rfl⟩
      refine ih nextCi (curLen + p + 1) (curFresh + p) ⟨tl, pClose⟩
        (by simp at hfuel; omega) hnext_lt (by omega) (by omega) ?_ ?_
      · intro i hi
        have hc := hcontacts (i + 1) (by simp; omega)
        dsimp only at hc ⊢
        cases i <;> simpa using hc
      · dsimp only
        refine ⟨by omega, by omega, by omega, ?_⟩
        cases tl with
        | nil => simpa using hnoE_cl
        | cons t0 ts => simpa [List.getLast_cons] using hnoE_cl

/-! ## §2 Contact Extraction & Fresh-Index Algebra -/

/-- Find shared vertices of the rotated face and current hole, recording both positions. -/
def extractContactsAux (hc F_rot : List ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | j + 1 =>
    let rest := extractContactsAux hc F_rot j
    if hj : 2 ≤ j ∧ j < F_rot.length then
      let v := F_rot[j]'hj.2
      if v ∈ hc then rest ++ [(j, hc.idxOf v)] else rest
    else rest

theorem extractContactsAux_mem {hc F_rot : List ℕ} :
    ∀ n p, p ∈ extractContactsAux hc F_rot n ↔
      ∃ (_hj1 : 2 ≤ p.1) (_hj2 : p.1 < n) (hj3 : p.1 < F_rot.length),
        F_rot[p.1]'hj3 ∈ hc ∧ p.2 = hc.idxOf (F_rot[p.1]'hj3) := by
  intro n; induction n with
  | zero => intro p; simp [extractContactsAux]
  | succ n ih =>
    intro p; unfold extractContactsAux; dsimp only
    split_ifs with hn hmem
    · rw [List.mem_append, ih, List.mem_singleton]
      constructor
      · rintro (⟨h1, h2, h3, h4, h5⟩ | rfl)
        · exact ⟨h1, by omega, h3, h4, h5⟩
        · exact ⟨hn.1, by omega, hn.2, hmem, rfl⟩
      · rintro ⟨h1, h2, h3, h4, h5⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with hlt | heq
        · exact Or.inl ⟨h1, hlt, h3, h4, h5⟩
        · right; exact Prod.ext heq (by subst heq; exact h5)
    · rw [ih]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, by omega, h3, h4, h5⟩
      · rintro ⟨h1, h2, h3, h4, h5⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with hlt | heq
        · exact ⟨h1, hlt, h3, h4, h5⟩
        · subst heq; exact absurd h4 hmem
    · rw [ih]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, by omega, h3, h4, h5⟩
      · rintro ⟨h1, h2, h3, h4, h5⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with hlt | heq
        · exact ⟨h1, hlt, h3, h4, h5⟩
        · subst heq; exact absurd ⟨h1, h3⟩ hn

theorem extractContactsAux_fst_strict {hc F_rot : List ℕ} :
    ∀ n, List.Pairwise (· < ·) ((extractContactsAux hc F_rot n).map Prod.fst) := by
  intro n; induction n with
  | zero => simp [extractContactsAux]
  | succ n ih =>
    unfold extractContactsAux; dsimp only
    split
    · next hn =>
      split
      · rw [List.map_append, List.pairwise_append]
        refine ⟨ih, by simp, fun a ha b hb => ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb; subst hb
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        obtain ⟨_, hlt, _, _, _⟩ := (extractContactsAux_mem _ p).mp hp
        exact hlt
      · exact ih
    · exact ih

/-- Convert successive face contacts into hole positions and counts of intervening fresh
vertices. -/
def buildSpecContacts : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | prevJ, (j, ci) :: rest => (ci, j - prevJ - 1) :: buildSpecContacts j rest

theorem buildSpecContacts_length (prevJ : ℕ) (cs : List (ℕ × ℕ)) :
    (buildSpecContacts prevJ cs).length = cs.length := by
  induction cs generalizing prevJ with
  | nil => rfl
  | cons p rest ih => simp [buildSpecContacts, ih]

theorem buildSpecContacts_getElem :
    ∀ (prevJ : ℕ) (cs : List (ℕ × ℕ)) (i : ℕ) (hi : i < cs.length),
      (buildSpecContacts prevJ cs)[i]'(by rw [buildSpecContacts_length]; exact hi) =
        ((cs[i]'hi).2, (cs[i]'hi).1 - (if _h0 : i = 0 then prevJ else (cs[i - 1]'(by omega)).1) - 1)
          := by
  intro prevJ cs
  induction cs generalizing prevJ with
  | nil => intro i hi; simp at hi
  | cons p rest ih =>
    intro i hi
    cases i with
    | zero => simp [buildSpecContacts]
    | succ i' =>
      simp only [buildSpecContacts, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceDIte,
        Nat.add_sub_cancel]
      rw [ih p.1 i' (by simpa using hi)]
      cases i' with
      | zero => simp
      | succ i'' => simp

/-- Encode the contacts and the number of fresh vertices after the final contact. -/
def buildPeelSpec (k : ℕ) (cs : List (ℕ × ℕ)) : PeelSpec :=
  let lastJ := if h : cs = [] then 1 else (cs.getLast h).1
  ⟨buildSpecContacts 1 cs, k - lastJ - 1⟩

/-- Fresh indices `< n` (those `t ≥ 2` not in `cs.map Prod.fst`). -/
def freshIndices (cs : List (ℕ × ℕ)) (n : ℕ) : List ℕ :=
  (List.range n).filter fun t => decide (2 ≤ t) && !(cs.map Prod.fst).contains t

/-- Read the rotated face vertices at the indices that do not contact the current hole. -/
def freshVertList (F_rot : List ℕ) (cs : List (ℕ × ℕ)) : List ℕ :=
  (freshIndices cs F_rot.length).map fun t => F_rot.getD t 0

theorem freshIndices_nodup (cs : List (ℕ × ℕ)) (n : ℕ) : (freshIndices cs n).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem mem_freshIndices {cs : List (ℕ × ℕ)} {n t : ℕ} :
    t ∈ freshIndices cs n ↔ t < n ∧ 2 ≤ t ∧ t ∉ cs.map Prod.fst := by
  simp [freshIndices, List.mem_filter, List.mem_range, Bool.and_eq_true]

theorem freshIndices_succ (cs : List (ℕ × ℕ)) (n : ℕ) :
    freshIndices cs (n + 1) =
      freshIndices cs n ++ if 2 ≤ n ∧ n ∉ cs.map Prod.fst then [n] else [] := by
  unfold freshIndices
  rw [List.range_succ, List.filter_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil]
  by_cases h : 2 ≤ n ∧ n ∉ cs.map Prod.fst
  · have hb : (decide (2 ≤ n) && !(cs.map Prod.fst).contains n) = true := by
      simp [h.1, h.2]
    rw [hb, ite_eq_left_iff.mpr fun h' => absurd h h']; simp
  · have hb : (decide (2 ≤ n) && !(cs.map Prod.fst).contains n) = false := by
      cases h1 : decide (2 ≤ n)
      · simp
      · cases h2 : (cs.map Prod.fst).contains n
        · exfalso; exact h ⟨of_decide_eq_true h1, by simpa using h2⟩
        · simp
    rw [hb, ite_eq_right_iff.mpr fun h' => absurd h' h]; simp

theorem freshIndices_le_two (cs : List (ℕ × ℕ)) {n : ℕ} (hn : n ≤ 2) :
    freshIndices cs n = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro t ht; have := mem_freshIndices.mp ht; omega

theorem freshIndices_split {cs : List (ℕ × ℕ)} {a b : ℕ} (hab : a ≤ b) :
    freshIndices cs b =
      freshIndices cs a ++
      ((List.range (b - a)).map (· + a)).filter
        (fun t => decide (2 ≤ t) && !(cs.map Prod.fst).contains t) := by
  unfold freshIndices
  have hr : List.range b = List.range a ++ (List.range (b - a)).map (· + a) := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    rw [List.getElem_range]
    by_cases hia : i < a
    · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range]
      simp; omega
  rw [hr, List.filter_append]

theorem freshIndices_getElem_of_fresh {cs : List (ℕ × ℕ)} {k j : ℕ}
    (hj2 : 2 ≤ j) (hjk : j < k) (hnot : j ∉ cs.map Prod.fst) :
    (freshIndices cs j).length < (freshIndices cs k).length ∧
    (freshIndices cs k)[(freshIndices cs j).length]'(by
      have hsp := freshIndices_split (cs := cs) (a := j) (b := k) (Nat.le_of_lt hjk)
      have hcons : (List.range (k - j)).map (· + j) = j :: (List.range (k - j - 1)).map (· + (j +
        1)) := by
        apply List.ext_getElem (by simp; omega)
        intro i hi1 hi2
        cases i with
        | zero => simp
        | succ i' => simp; omega
      rw [hsp, hcons, List.filter_cons,
        show (decide (2 ≤ j) && !(cs.map Prod.fst).contains j) = true by simp [hj2, hnot]]
      simp) = j := by
  have hsp := freshIndices_split (cs := cs) (a := j) (b := k) (Nat.le_of_lt hjk)
  have hcons : (List.range (k - j)).map (· + j) = j :: (List.range (k - j - 1)).map (· + (j + 1)) :=
    by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    cases i with
    | zero => simp
    | succ i' => simp; omega
  have hfilt : freshIndices cs k =
      freshIndices cs j ++ j :: (((List.range (k - j - 1)).map (· + (j + 1))).filter
        (fun t => decide (2 ≤ t) && !(cs.map Prod.fst).contains t)) := by
    rw [hsp, hcons, List.filter_cons,
      show (decide (2 ≤ j) && !(cs.map Prod.fst).contains j) = true by simp [hj2, hnot]]
    simp
  refine ⟨by rw [hfilt]; simp, ?_⟩
  have hlt1 : (freshIndices cs j).length < (freshIndices cs k).length := by rw [hfilt]; simp
  have hlt2 : (freshIndices cs j).length <
      (freshIndices cs j ++ j :: (((List.range (k - j - 1)).map (· + (j + 1))).filter
        (fun t => decide (2 ≤ t) && !(cs.map Prod.fst).contains t))).length := by simp
  have heq : (freshIndices cs k)[(freshIndices cs j).length]'hlt1 =
      (freshIndices cs j ++ j :: (((List.range (k - j - 1)).map (· + (j + 1))).filter
        (fun t => decide (2 ≤ t) && !(cs.map Prod.fst).contains t)))[(freshIndices cs
          j).length]'hlt2 := by
    congr 1
  rw [heq, List.getElem_append_right le_rfl]
  rw [getElem_eq_of_eqI _ (by simp) (Nat.sub_self _)]; rfl

theorem freshVertList_getElem_of_fresh {F_rot : List ℕ} {cs : List (ℕ × ℕ)} {j : ℕ}
    (hj2 : 2 ≤ j) (hjk : j < F_rot.length) (hnot : j ∉ cs.map Prod.fst) :
    (freshIndices cs j).length < (freshVertList F_rot cs).length ∧
    (freshVertList F_rot cs)[(freshIndices cs j).length]'(by
      rw [freshVertList, List.length_map]
      exact (freshIndices_getElem_of_fresh hj2 hjk hnot).1) = F_rot[j]'hjk := by
  obtain ⟨hlt, hget⟩ := freshIndices_getElem_of_fresh hj2 hjk hnot
  refine ⟨by rw [freshVertList, List.length_map]; exact hlt, ?_⟩
  simp only [freshVertList, List.getElem_map, hget, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hjk]; rfl

theorem freshIndices_len_between {cs : List (ℕ × ℕ)} {a b : ℕ}
    (ha : 1 ≤ a) (hab : a < b)
    (hno : ∀ t, a < t → t < b → t ∉ cs.map Prod.fst) :
    ∀ r ≤ b - a - 1,
      (freshIndices cs (a + 1 + r)).length = (freshIndices cs (a + 1)).length + r := by
  intro r; induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have hne : 2 ≤ a + 1 + r ∧ a + 1 + r ∉ cs.map Prod.fst :=
      ⟨by omega, hno (a + 1 + r) (by omega) (by omega)⟩
    rw [show a + 1 + (r + 1) = (a + 1 + r) + 1 by omega, freshIndices_succ, List.length_append,
      ih (by omega), ite_eq_left_iff.mpr fun h => absurd hne h]
    simp; omega

theorem freshIndices_len_step_contact {cs : List (ℕ × ℕ)} {j : ℕ} (hj : j ∈ cs.map Prod.fst) :
    (freshIndices cs (j + 1)).length = (freshIndices cs j).length := by
  rw [freshIndices_succ, ite_eq_right_iff.mpr fun h => absurd hj h.2, List.append_nil]

/-! ## §3 Exact Sub-Hole Interval Accounting (`SubHoleRec`) -/

/-- The endpoints, fresh-vertex allocation and boundary of one hole created by peeling a face. -/
structure SubHoleRec where
  /-- Position of the first contact on the previous hole boundary. -/
  iStart : ℕ
  /-- Position of the final contact on the previous hole boundary. -/
  iEnd : ℕ
  /-- Position of the first contact on the rotated inserted face. -/
  jStart : ℕ
  /-- Position of the final contact on the rotated inserted face. -/
  jEnd : ℕ
  /-- First vertex index reserved for the fresh segment of this hole. -/
  vStart : ℕ
  /-- Boundary cycle formed from the old hole arc and the reversed fresh segment. -/
  hole : List ℕ

/-- Construct the holes between successive contacts and advance the fresh-vertex index. -/
def buildIntervalsAux (C : List ℕ) :
    List (ℕ × ℕ) → ℕ → ℕ → ℕ → List SubHoleRec
  | [], _, _, _ => []
  | (j, ci) :: rest, lastJ, lastCi, nextV =>
    let p := j - lastJ - 1
    let fresh := freshRange nextV p
    let rec1 :=
      if p == 0 && ci == lastCi + 1 then []
      else [⟨lastCi, ci, lastJ, j, nextV, arcSlice C lastCi ci ++ fresh.reverse⟩]
    rec1 ++ buildIntervalsAux C rest j ci (nextV + p)

/-- Construct the holes between contacts and the closing hole after the last contact. -/
def allIntervals (C : List ℕ) (k : ℕ) (nv : ℕ) (cs : List (ℕ × ℕ)) : List SubHoleRec :=
  let init := buildIntervalsAux C cs 1 1 nv
  let lastJ := if h : cs = [] then 1 else (cs.getLast h).1
  let lastCi := if h : cs = [] then 1 else (cs.getLast h).2
  let preFresh := ((buildSpecContacts 1 cs).map Prod.snd).sum
  let pClose := k - lastJ - 1
  let freshClose := freshRange (nv + preFresh) pClose
  let cl :=
    if pClose == 0 && C.length == lastCi + 1 then []
    else [⟨lastCi, C.length, lastJ, k, nv + preFresh, arcSlice C lastCi C.length ++
      freshClose.reverse⟩]
  init ++ cl

/-- Every step in `applyContacts` matches `buildIntervalsAux`, `freshIndices`, and `F_rot.take`! -/
theorem applyContacts_master
    (C : List ℕ) (φ φ' : ℕ → ℕ) (F_rot : List ℕ) (nv : ℕ) (cs_all : List (ℕ × ℕ))
    (hφ_old : ∀ v < nv, φ' v = φ v)
    (hC_lt : ∀ v ∈ C, v < nv)
    (hφ_fresh : ∀ (j : ℕ) (_ : 2 ≤ j) (hj : j < F_rot.length), j ∉ cs_all.map Prod.fst →
      φ' (nv + (freshIndices cs_all j).length) = F_rot[j]'hj) :
    ∀ (cs : List (ℕ × ℕ)) (lastJ lastCi : ℕ) (faceAcc : List ℕ) (holesAcc : List (List ℕ)),
      1 ≤ lastJ → lastJ < F_rot.length →
      1 ≤ lastCi → lastCi < C.length →
      (∀ t, lastJ < t → t < F_rot.length → (t ∈ cs.map Prod.fst ↔ t ∈ cs_all.map Prod.fst)) →
      List.Pairwise (· < ·) (lastJ :: cs.map Prod.fst) →
      List.Pairwise (· < ·) (lastCi :: cs.map Prod.snd) →
      (∀ p ∈ cs, ∃ (h1 : p.1 < F_rot.length) (h2 : p.2 < C.length),
        φ (C[p.2]'h2) = F_rot[p.1]'h1) →
      faceAcc.map φ' = F_rot.take (lastJ + 1) →
      (∀ v ∈ faceAcc, v < nv + (freshIndices cs_all (lastJ + 1)).length) →
      let nextV := nv + (freshIndices cs_all (lastJ + 1)).length
      let res := applyContacts C (buildSpecContacts lastJ cs) lastCi nextV faceAcc holesAcc
      let endJ := if h : cs = [] then lastJ else (cs.getLast h).1
      let endCi := if h : cs = [] then lastCi else (cs.getLast h).2
      res.1 = endCi ∧
      res.2.1 = nv + (freshIndices cs_all (endJ + 1)).length ∧
      res.2.1 = nextV + ((buildSpecContacts lastJ cs).map Prod.snd).sum ∧
      res.2.2.1.map φ' = F_rot.take (endJ + 1) ∧
      (∀ v ∈ res.2.2.1, v < nv + (freshIndices cs_all (endJ + 1)).length) ∧
      res.2.2.2 = holesAcc ++ (buildIntervalsAux C cs lastJ lastCi nextV).map SubHoleRec.hole := by
  intro cs
  induction cs with
  | nil =>
    intro lastJ lastCi faceAcc holesAcc _ _ _ _ _ _ _ _ hacc hlt
    refine ⟨rfl, rfl, by simp [buildSpecContacts, applyContacts],
      by simpa [buildSpecContacts, applyContacts] using hacc,
      by simpa [buildSpecContacts, applyContacts] using hlt,
      by simp [buildSpecContacts, applyContacts, buildIntervalsAux]⟩
  | cons hd tl ih =>
    intro lastJ lastCi faceAcc holesAcc hlj1 hlj2 hlci1 hlci2 hagree hpwJ hpwCi hmatch hacc hlt
    rcases hd with ⟨j, ci⟩
    have hpwJ_c := List.pairwise_cons.mp hpwJ
    have hpwCi_c := List.pairwise_cons.mp hpwCi
    have hlj_lt : lastJ < j := hpwJ_c.1 j (by simp)
    have hlci_lt : lastCi < ci := hpwCi_c.1 ci (by simp)
    have hhd_m := hmatch (j, ci) (List.mem_cons_self ..)
    obtain ⟨hj_lt, hci_lt, hmatch_hd⟩ := hhd_m
    dsimp only at hj_lt hci_lt hmatch_hd
    have hno_between : ∀ t, lastJ < t → t < j → t ∉ cs_all.map Prod.fst := by
      intro t ht1 ht2 htin
      have htin' : t ∈ ((j, ci) :: tl).map Prod.fst := (hagree t ht1 (by omega)).mpr htin
      simp only [List.map_cons, List.mem_cons] at htin'
      rcases htin' with rfl | htl
      · omega
      · have := (List.pairwise_cons.mp hpwJ_c.2).1 t htl; omega
    have hj_in_all : j ∈ cs_all.map Prod.fst := (hagree j hlj_lt hj_lt).mp (by simp)
    set p := j - lastJ - 1
    set nextV := nv + (freshIndices cs_all (lastJ + 1)).length
    have hfresh_len_j : (freshIndices cs_all (j + 1)).length = (freshIndices cs_all (lastJ +
      1)).length + p := by
      rw [freshIndices_len_step_contact hj_in_all]
      have h1 := freshIndices_len_between hlj1 hlj_lt hno_between p le_rfl
      rwa [show lastJ + 1 + p = j by omega] at h1
    have hnextV_eq : nextV + p = nv + (freshIndices cs_all (j + 1)).length := by omega
    -- Compute `(faceAcc ++ freshRange nextV p ++ [C.getD ci 0]).map φ'`!
    have hfresh_map : (freshRange nextV p).map φ' = (F_rot.drop (lastJ + 1)).take p := by
      apply List.ext_getElem (by simp [freshRange]; omega)
      intro r hr1 hr2
      have hrp : r < p := by simpa [freshRange] using hr1
      simp only [freshRange, List.map_map, List.getElem_map, List.getElem_range,
        Function.comp_apply,
        List.getElem_take, List.getElem_drop]
      have hlen_r := freshIndices_len_between hlj1 hlj_lt hno_between r (by omega)
      have hidx_eq : r + nextV = nv + (freshIndices cs_all (lastJ + 1 + r)).length := by omega
      rw [hidx_eq]
      exact hφ_fresh (lastJ + 1 + r) (by omega) (by omega) (hno_between (lastJ + 1 + r) (by omega)
        (by omega))
    have hci_map : φ' (C.getD ci 0) = F_rot[j]'hj_lt := by
      have hget : C.getD ci 0 = C[ci]'hci_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci_lt]; rfl
      rw [hget, hφ_old _ (hC_lt _ (List.getElem_mem hci_lt)), hmatch_hd]
    have hacc' : (faceAcc ++ freshRange nextV p ++ [C.getD ci 0]).map φ' = F_rot.take (j + 1) := by
      rw [List.map_append, List.map_append, hacc, hfresh_map, List.map_singleton, hci_map]
      apply List.ext_getElem (by simp; omega)
      intro t ht1 ht2
      have htk : t < j + 1 := by simp at ht2; omega
      rw [List.getElem_take]
      by_cases h1 : t < lastJ + 1
      · have hlen1 : (F_rot.take (lastJ + 1)).length = lastJ + 1 := List.length_take_of_le (by
        omega)
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega),
          List.getElem_take]
      · by_cases h2 : t < j
        · have hlen1 : (F_rot.take (lastJ + 1)).length = lastJ + 1 := List.length_take_of_le (by
          omega)
          have hlen2 : ((F_rot.drop (lastJ + 1)).take p).length = p := by simp; omega
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega),
            List.getElem_take, List.getElem_drop]
          exact getElem_eq_of_eqI _ _ (by omega)
        · have hteq : t = j := by omega
          have hlen12 : (F_rot.take (lastJ + 1) ++ (F_rot.drop (lastJ + 1)).take p).length = j := by
            simp; omega
          rw [List.getElem_append_right (by omega)]
          have h0 : t - (F_rot.take (lastJ + 1) ++ (F_rot.drop (lastJ + 1)).take p).length = 0 := by
            omega
          rw [getElem_eq_of_eqI _ (by simp) h0]
          exact getElem_eq_of_eqI hj_lt _ hteq.symm
    have hlt' : ∀ v ∈ faceAcc ++ freshRange nextV p ++ [C.getD ci 0],
        v < nv + (freshIndices cs_all (j + 1)).length := by
      intro v hv
      rcases List.mem_append.mp hv with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · have := hlt v h1; omega
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h2
          have := List.mem_range.mp hr; omega
      · simp only [List.mem_singleton] at h3; subst h3
        have hget : C.getD ci 0 = C[ci]'hci_lt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci_lt]; rfl
        rw [hget]; have := hC_lt _ (List.getElem_mem hci_lt); omega
    have hagree' : ∀ t, j < t → t < F_rot.length → (t ∈ tl.map Prod.fst ↔ t ∈ cs_all.map Prod.fst)
      := by
      intro t ht1 ht2
      rw [← hagree t (by omega) ht2]
      simp [show t ≠ j by omega]
    set holesAcc' := if p == 0 && ci == lastCi + 1 then holesAcc
      else holesAcc ++ [arcSlice C lastCi ci ++ (freshRange nextV p).reverse]
    have hih := ih j ci (faceAcc ++ freshRange nextV p ++ [C.getD ci 0]) holesAcc'
      (by omega) hj_lt (by omega) hci_lt hagree' hpwJ_c.2 hpwCi_c.2
      (fun q hq => hmatch q (List.mem_cons_of_mem _ hq)) hacc' hlt'
    simp only [buildSpecContacts, applyContacts, buildIntervalsAux]
    rw [← hnextV_eq] at hih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hih.1]; cases tl <;> simp [List.getLast_cons]
    · rw [hih.2.1]; cases tl <;> simp [List.getLast_cons]
    · rw [hih.2.2.1]; simp only [List.map_cons, List.sum_cons]; omega
    · rw [hih.2.2.2.1]; cases tl <;> simp [List.getLast_cons]
    · have hlt_res := hih.2.2.2.2.1
      cases tl with
      | nil => exact hlt_res
      | cons t0 ts =>
        simp only [List.cons_ne_nil, ↓reduceDIte] at hlt_res ⊢
        exact hlt_res
    · rw [hih.2.2.2.2.2]
      dsimp only [holesAcc', p]
      by_cases hseal : (j - lastJ - 1 == 0 && ci == lastCi + 1) = true
      · simp [hseal]
      · simp [hseal, List.append_assoc]

/-! ## §4 Exact Dart Characterization of Every Emitted Sub-Hole -/

/-- For a sub-hole `sh = arcSlice hc iStart iEnd ++ freshArc.reverse` (where `freshArc` consists of
`F_rot[jStart + 1 .. jEnd - 1]`, `F_rot[jStart] = hc[iStart]`, `F_rot[jEnd % k] = hc[iEnd % m]`),
`d ∈ listPairs sh` iff EITHER `d` is an arc dart `(hc[i], hc[(i+1)%m])` for `iStart ≤ i < iEnd`
OR `d` is a reversed face dart `(F_rot[(j+1)%k], F_rot[j])` for `jStart ≤ j < jEnd`! -/
theorem subHole_listPairs_iff {hc F_rot : List ℕ}
    (hm3 : 3 ≤ hc.length) (hk3 : 3 ≤ F_rot.length)
    {iStart iEnd jStart jEnd : ℕ}
    (_hi1 : 1 ≤ iStart) (hi2 : iStart < iEnd) (hi3 : iEnd ≤ hc.length)
    (hj1 : 1 ≤ jStart) (hj2 : jStart < jEnd) (hj3 : jEnd ≤ F_rot.length)
    (hmatch1 : F_rot[jStart]'(by omega) = hc[iStart]'(by omega))
    (hmatch2 : F_rot[jEnd % F_rot.length]'(Nat.mod_lt _ (by omega)) =
      hc[iEnd % hc.length]'(Nat.mod_lt _ (by omega)))
    (hunsealed : ¬(jEnd = jStart + 1 ∧ iEnd = iStart + 1)) :
    let p := jEnd - jStart - 1
    let freshArc := (F_rot.drop (jStart + 1)).take p
    let sh := arcSlice hc iStart iEnd ++ freshArc.reverse
    3 ≤ sh.length ∧
    ∀ d : ℕ × ℕ, d ∈ listPairs sh ↔
      (∃ (i : ℕ) (_ : iStart ≤ i) (hi_lt : i < iEnd),
        d = (hc[i]'(by omega), hc[(i + 1) % hc.length]'(Nat.mod_lt _ (by omega)))) ∨
      (∃ (j : ℕ) (_ : jStart ≤ j) (hj_lt : j < jEnd),
        d = (F_rot[(j + 1) % F_rot.length]'(Nat.mod_lt _ (by omega)), F_rot[j]'(by omega))) := by
  dsimp only
  set p := jEnd - jStart - 1
  set freshArc := (F_rot.drop (jStart + 1)).take p
  set sh := arcSlice hc iStart iEnd ++ freshArc.reverse
  have hhc_ne : hc ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
  have harc_len : (arcSlice hc iStart iEnd).length = iEnd - iStart + 1 :=
    arcSlice_length (by omega) hi3 hhc_ne
  have hfr_len : freshArc.length = p := by simp [freshArc]; omega
  have hsh_len : sh.length = (iEnd - iStart + 1) + p := by
    rw [List.length_append, harc_len, List.length_reverse, hfr_len]
  have hsh3 : 3 ≤ sh.length := by omega
  have hsh_get_arc : ∀ t (ht : t < iEnd - iStart + 1),
      sh[t]'(by omega) = hc[(iStart + t) % hc.length]'(Nat.mod_lt _ (by omega)) := by
    intro t ht
    simp only [sh, List.getElem_append_left (by omega : t < (arcSlice hc iStart iEnd).length)]
    exact arcSlice_getElem (by omega) hi3 hhc_ne (by omega)
  have hsh_get_fr : ∀ a (ha : a < p),
      sh[(iEnd - iStart + 1) + a]'(by omega) = F_rot[jEnd - 1 - a]'(by omega) := by
    intro a ha
    simp only [sh, List.getElem_append_right (by omega : (arcSlice hc iStart iEnd).length ≤ (iEnd -
      iStart + 1) + a)]
    have hsub : (iEnd - iStart + 1) + a - (arcSlice hc iStart iEnd).length = a := by omega
    rw [getElem_eq_of_eqI _ (by rw [List.length_reverse, hfr_len]; exact ha) hsub,
      List.getElem_reverse, List.getElem_take, List.getElem_drop]
    exact getElem_eq_of_eqI _ _ (by rw [hfr_len]; omega)
  have hrev_pair : ∀ a (ha : a ≤ p),
      (sh[(iEnd - iStart) + a]'(by omega), sh[((iEnd - iStart) + a + 1) % sh.length]'(Nat.mod_lt _
        (by omega))) =
        (F_rot[(jEnd - 1 - a + 1) % F_rot.length]'(Nat.mod_lt _ (by omega)),
         F_rot[jEnd - 1 - a]'(by omega)) := by
    intro a ha
    set idx := (iEnd - iStart) + a
    set j := jEnd - 1 - a
    by_cases ha0 : a = 0
    · have hidx_eq : idx = iEnd - iStart := by omega
      have hj_eq : j = jEnd - 1 := by omega
      have he1 : sh[idx]'(by omega) = F_rot[(j + 1) % F_rot.length]'(Nat.mod_lt _ (by omega)) := by
        rw [getElem_eq_of_eqI _ (by omega : iEnd - iStart < sh.length) hidx_eq,
          hsh_get_arc (iEnd - iStart) (by omega)]
        have hm1 : (iStart + (iEnd - iStart)) % hc.length = iEnd % hc.length :=
          congrArg (· % hc.length) (by omega)
        rw [getElem_eq_of_eqI _ (Nat.mod_lt _ (by omega)) hm1, ← hmatch2]
        exact getElem_eq_of_eqI _ _ (congrArg (· % F_rot.length) (by omega))
      have he2 : sh[(idx + 1) % sh.length]'(Nat.mod_lt _ (by omega)) = F_rot[j]'(by omega) := by
        by_cases hp0 : p = 0
        · have hwrap : (idx + 1) % sh.length = 0 := by
            rw [show idx + 1 = sh.length by omega, Nat.mod_self]
          rw [getElem_eq_of_eqI _ (by omega : 0 < sh.length) hwrap, hsh_get_arc 0 (by omega),
            getElem_eq_of_eqI _ (by omega : iStart < hc.length) (by rw [Nat.add_zero,
              Nat.mod_eq_of_lt (by omega)]),
            ← hmatch1]
          exact getElem_eq_of_eqI _ _ (by omega)
        · have hmod1 : (idx + 1) % sh.length = (iEnd - iStart + 1) + 0 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [getElem_eq_of_eqI _ (by omega : (iEnd - iStart + 1) + 0 < sh.length) hmod1,
            hsh_get_fr 0 (by omega)]
          exact getElem_eq_of_eqI _ _ (by omega)
      exact Prod.ext he1 he2
    · have ha1 : a - 1 < p := by omega
      have he1 : sh[idx]'(by omega) = F_rot[(j + 1) % F_rot.length]'(Nat.mod_lt _ (by omega)) := by
        rw [getElem_eq_of_eqI _ (by omega : (iEnd - iStart + 1) + (a - 1) < sh.length) (by omega),
          hsh_get_fr (a - 1) ha1]
        exact getElem_eq_of_eqI _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      have he2 : sh[(idx + 1) % sh.length]'(Nat.mod_lt _ (by omega)) = F_rot[j]'(by omega) := by
        by_cases halast : a = p
        · have hwrap : (idx + 1) % sh.length = 0 := by
            rw [show idx + 1 = sh.length by omega, Nat.mod_self]
          rw [getElem_eq_of_eqI _ (by omega : 0 < sh.length) hwrap, hsh_get_arc 0 (by omega),
            getElem_eq_of_eqI _ (by omega : iStart < hc.length) (by rw [Nat.add_zero,
              Nat.mod_eq_of_lt (by omega)]),
            ← hmatch1]
          exact getElem_eq_of_eqI _ _ (by omega)
        · have hmod1 : (idx + 1) % sh.length = (iEnd - iStart + 1) + a := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [getElem_eq_of_eqI _ (by omega : (iEnd - iStart + 1) + a < sh.length) hmod1,
            hsh_get_fr a (by omega)]
      exact Prod.ext he1 he2
  refine ⟨hsh3, fun d => ⟨?_, ?_⟩⟩
  · intro hd
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hd
    have hidxS : idx < sh.length := by rw [← listPairs_length]; exact hidx
    rw [listPairs_getElem hidxS]
    by_cases h1 : idx < iEnd - iStart
    · left
      refine ⟨iStart + idx, by omega, by omega, ?_⟩
      have hmod1 : (idx + 1) % sh.length = idx + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hsh_get_arc idx (by omega),
        getElem_eq_of_eqI _ (by omega : idx + 1 < sh.length) hmod1,
        hsh_get_arc (idx + 1) (by omega)]
      refine Prod.ext (getElem_eq_of_eqI _ _ (Nat.mod_eq_of_lt (by omega)))
        (getElem_eq_of_eqI _ _ (congrArg (· % hc.length) (by omega)))
    · right
      let a := idx - (iEnd - iStart)
      refine ⟨jEnd - 1 - a, by omega, by omega, ?_⟩
      have hp := hrev_pair a (by omega)
      refine Prod.ext ?_ ?_
      · exact (getElem_eq_of_eqI hidxS (by omega) (by omega)).trans (congrArg Prod.fst hp)
      · exact (getElem_eq_of_eqI (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
          (congrArg (· % sh.length) (by omega))).trans (congrArg Prod.snd hp)
  · rintro (⟨i, hi_lo, hi_hi, rfl⟩ | ⟨j, hj_lo, hj_hi, rfl⟩)
    · let idx := i - iStart
      have hidx : idx < sh.length := by omega
      have hlp := listPairs_getElem hidx
      have hmod1 : (idx + 1) % sh.length = idx + 1 := Nat.mod_eq_of_lt (by omega)
      have heq : (listPairs sh)[idx]'(by rw [listPairs_length]; exact hidx) =
          (hc[i]'(by omega), hc[(i + 1) % hc.length]'(Nat.mod_lt _ (by omega))) := by
        rw [hlp, hsh_get_arc idx (by omega),
          getElem_eq_of_eqI _ (by omega : idx + 1 < sh.length) hmod1,
          hsh_get_arc (idx + 1) (by omega)]
        exact Prod.ext (getElem_eq_of_eqI _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega))
          (getElem_eq_of_eqI _ _ (congrArg (· % hc.length) (by omega)))
      rw [← heq]; exact List.getElem_mem _
    · let a := jEnd - 1 - j
      let idx := (iEnd - iStart) + a
      have hidx : idx < sh.length := by omega
      have hp := hrev_pair a (by omega)
      have heq : (listPairs sh)[idx]'(by rw [listPairs_length]; exact hidx) =
          (F_rot[(j + 1) % F_rot.length]'(Nat.mod_lt _ (by omega)), F_rot[j]'(by omega)) := by
        rw [listPairs_getElem hidx, hp]
        exact Prod.ext (getElem_eq_of_eqI _ _ (congrArg (· % F_rot.length) (by omega)))
          (getElem_eq_of_eqI _ _ (by omega))
      rw [← heq]; exact List.getElem_mem _

end Kepler.Text.Tame.Static
end

/-! ### Section: `JordanPeelBlocks` -/
section
namespace Kepler.Text.Tame.Static

open Kepler.Text
open Kepler.Text.Loop
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Graphs.StaticCert

private theorem getElem_eq_of_eqB {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-! ## §1 Block Surgery Lemmas -/

/-- If `B` is `BlockValid` for `D_placed` and disjoint from `listPairs F`, then `B` is
still `BlockValid` for `D_placed ++ listPairs F`. -/
theorem block_extend_disjoint {L : fgraph ℕ} {hL : GoodList L}
    {D_placed : List (ℕ × ℕ)} {F : List ℕ} {v : ℕ} {din dout : ℕ × ℕ} {B : List (ℕ × ℕ)}
    (hb : BlockValid L hL D_placed v din dout B)
    (hdisj : ∀ x ∈ B, x ∉ listPairs F) :
    BlockValid L hL (D_placed ++ listPairs F) v din dout B :=
  ⟨hb.ne_nil, hb.nodup, hb.head_eq, hb.last_eq, hb.step, fun x hx =>
    let ⟨h1, h2, h3⟩ := hb.in_rem x hx
    ⟨h1, fun h => (List.mem_append.mp h).elim h2 (hdisj x hx), h3⟩⟩

/-- Splitting a block at its **start** (`drop (pos + 1)`):
If `q = B[pos] ∈ B` with `pos + 1 < B.length`, `q` is the UNIQUE dart of `listPairs F` with `.1 =
v`,
and `din' = (q.2, q.1)` (so `f(din') = n⁻¹(q)`), then `B.drop (pos + 1)` is `BlockValid` for
`D_placed ++ listPairs F` with `(din', dout)`. -/
theorem block_split_drop {L : fgraph ℕ} {hL : GoodList L}
    {D_placed : List (ℕ × ℕ)} {F : List ℕ} {v : ℕ} {din dout : ℕ × ℕ} {B : List (ℕ × ℕ)}
    (hb : BlockValid L hL D_placed v din dout B)
    {pos : ℕ} (hpos : pos + 1 < B.length)
    (huniqF : ∀ d ∈ listPairs F, d.1 = v → d = B[pos]'(by omega)) :
    let q := B[pos]'(by omega)
    BlockValid L hL (D_placed ++ listPairs F) v (q.2, q.1) dout (B.drop (pos + 1)) := by
  dsimp only
  set q := B[pos]'(by omega)
  have hne : B.drop (pos + 1) ≠ [] := List.length_pos_iff_ne_nil.mp (by simp; omega)
  refine ⟨hne, hb.nodup.drop, ?_, ?_, ?_, ?_⟩
  · rw [List.head_eq_getElem_zero, List.getElem_drop]
    rw [getElem_eq_of_eqB _ hpos (Nat.add_zero _), hb.step pos hpos]
    have hqL : q ∈ listOfDarts L := (hb.in_rem q (List.getElem_mem _)).1
    rw [nodeMap_symm_eq_faceMap_edgeMap_HL hL, edgeMap_HL hL hqL]
  · rw [List.getLast_drop hne]; exact hb.last_eq
  · intro j hj
    simp only [List.getElem_drop]
    have hj' : (pos + 1 + j) + 1 < B.length := by simp at hj; omega
    rw [getElem_eq_of_eqB _ hj' (by omega)]
    exact hb.step (pos + 1 + j) hj'
  · intro x hx
    have hxB : x ∈ B := List.mem_of_mem_drop hx
    obtain ⟨hxL, hxRem, hxFst⟩ := hb.in_rem x hxB
    refine ⟨hxL, fun h => (List.mem_append.mp h).elim hxRem fun hxF => ?_, hxFst⟩
    have hxeq : x = q := huniqF x hxF hxFst
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_drop] at hkx
    have := (List.Nodup.getElem_inj_iff hb.nodup).mp (hkx.trans hxeq)
    omega

/-- Splitting a block at its **end** (`take pos`):
If `q = B[pos] ∈ B` with `0 < pos`, `q` is the UNIQUE dart of `listPairs F` with `.1 = v`,
and `n⁻¹(dout') = q`, then `B.take pos` is `BlockValid` for `D_placed ++ listPairs F`
with `(din, dout')`. -/
theorem block_split_take {L : fgraph ℕ} {hL : GoodList L}
    {D_placed : List (ℕ × ℕ)} {F : List ℕ} {v : ℕ} {din dout dout' : ℕ × ℕ} {B : List (ℕ × ℕ)}
    (hb : BlockValid L hL D_placed v din dout B)
    {pos : ℕ} (hpos0 : 0 < pos) (hpos : pos < B.length)
    (hdout' : (HL L hL).nodeMap.symm dout' = B[pos]'hpos)
    (huniqF : ∀ d ∈ listPairs F, d.1 = v → d = B[pos]'hpos) :
    BlockValid L hL (D_placed ++ listPairs F) v din dout' (B.take pos) := by
  have hlen : (B.take pos).length = pos := List.length_take_of_le (Nat.le_of_lt hpos)
  have hne : B.take pos ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
  refine ⟨hne, hb.nodup.take, ?_, ?_, ?_, ?_⟩
  · rw [List.head_eq_getElem_zero, List.getElem_take, ← List.head_eq_getElem_zero hb.ne_nil]
    exact hb.head_eq
  · rw [List.getLast_eq_getElem, List.getElem_take]
    apply (HL L hL).nodeMap.symm.injective
    have hidx : (B.take pos).length - 1 + 1 = pos := by omega
    rw [hdout', ← hb.step ((B.take pos).length - 1) (by omega)]
    exact getElem_eq_of_eqB _ _ hidx
  · intro j hj
    simp only [List.getElem_take]
    exact hb.step j (by omega)
  · intro x hx
    have hxB : x ∈ B := List.mem_of_mem_take hx
    obtain ⟨hxL, hxRem, hxFst⟩ := hb.in_rem x hxB
    refine ⟨hxL, fun h => (List.mem_append.mp h).elim hxRem fun hxF => ?_, hxFst⟩
    have hxeq : x = B[pos]'hpos := huniqF x hxF hxFst
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_take] at hkx
    have := (List.Nodup.getElem_inj_iff hb.nodup).mp (hkx.trans hxeq)
    omega

/-- Fresh vertex block: for a fresh vertex `v = F[j]` (no dart of `D_placed` has `.1 = v`),
with `F` congruent to `F₀ ∈ L`, `q_j = (F[j], F[(j+1)%k])` and `q_{j-1} = (F[j-1], F[j])`,
`din' = (F[(j+1)%k], F[j]) = e(q_j)` and `dout' = (F[j], F[j-1]) = e(q_{j-1}) = n(q_j)`,
the `(deg - 1)`-element `n⁻¹`-chain starting at `n⁻¹(q_j)` is `BlockValid` for `D_placed ++
listPairs F`. -/
theorem block_fresh_vertex {L : fgraph ℕ} {hL : GoodList L}
    (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    {D_placed : List (ℕ × ℕ)} {F₀ F : List ℕ} (hFL : F₀ ∈ L) (hF₀nd : F₀.Nodup) (hcong : cong F F₀)
    (hFnd : F.Nodup) (hk3 : 3 ≤ F.length)
    {j : ℕ} (hj1 : 1 ≤ j) (hjk : j < F.length)
    (hfresh : ∀ x ∈ D_placed, x.1 ≠ F[j]'hjk) :
    let _qj := (F[j]'hjk, F[(j + 1) % F.length]'(Nat.mod_lt _ (by omega)))
    let din' := (F[(j + 1) % F.length]'(Nat.mod_lt _ (by omega)), F[j]'hjk)
    let dout' := (F[j]'hjk, F[j - 1]'(by omega))
    ∃ B, BlockValid L hL (D_placed ++ listPairs F) (F[j]'hjk) din' dout' B := by
  dsimp only
  set qj := (F[j]'hjk, F[(j + 1) % F.length]'(Nat.mod_lt _ (by omega)))
  set qjm1 := (F[j - 1]'(by omega), F[j]'hjk)
  set din' := (F[(j + 1) % F.length]'(Nat.mod_lt _ (by omega)), F[j]'hjk)
  set dout' := (F[j]'hjk, F[j - 1]'(by omega))
  have hlp_iff : ∀ d, d ∈ listPairs F ↔ d ∈ listPairs F₀ := (listPairs_cong_iff hcong).1
  have hqj_F : qj ∈ listPairs F := by
    have := listPairs_getElem hjk; dsimp only [qj]; rw [← this]; exact List.getElem_mem _
  have hqjm1_F : qjm1 ∈ listPairs F := by
    have hlp := listPairs_getElem (show j - 1 < F.length by omega)
    have hm : (j - 1 + 1) % F.length = j := by rw [show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt
      hjk]
    rw [show qjm1 = (listPairs F)[j - 1]'(by rw [listPairs_length]; omega) by
      rw [hlp]; exact Prod.ext rfl (getElem_eq_of_eqB hjk _ hm.symm)]
    exact List.getElem_mem _
  have hqj_L : qj ∈ listOfDarts L := rxMemListDarts.mpr ⟨F₀, hFL, (hlp_iff qj).mp hqj_F⟩
  have hqjm1_L : qjm1 ∈ listOfDarts L := rxMemListDarts.mpr ⟨F₀, hFL, (hlp_iff qjm1).mp hqjm1_F⟩
  have hqj_D : qj ∈ (HL L hL).darts := (mem_darts_HL_iff hL).mpr hqj_L
  have hdeg2 : 2 ≤ ((HL L hL).node qj).ncard := by
    have hne1 : (HL L hL).nodeMap qj ≠ qj := hRest.nodeNondegenerate qj hqj_D
    have hsub : ({qj, (HL L hL).nodeMap qj} : Set (ℕ × ℕ)) ⊆ (HL L hL).node qj := by
      rintro x (rfl | rfl)
      · exact (HL L hL).mem_node_self qj
      · exact ⟨1, by simp⟩
    have h2 := Set.ncard_le_ncard hsub (orbitMap_finite (HL L hL).nodeMap_permutes qj)
    rwa [Set.ncard_pair hne1.symm] at h2
  let deg := ((HL L hL).node qj).ncard
  let B : List (ℕ × ℕ) := (List.range (deg - 1)).map fun t => ((HL L hL).nodeMap.symm ^ (t + 1)) qj
  have hB_len : B.length = deg - 1 := by simp [B]
  have hB_ne : B ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
  have hfix_n : ((HL L hL).nodeMap ^ deg) qj = qj := (HL L hL).pow_card_node_apply_self qj
  have hfix_ns : ((HL L hL).nodeMap.symm ^ deg) qj = qj := by
    change ((HL L hL).nodeMap⁻¹ ^ deg) qj = qj
    rw [inv_pow]
    exact ((HL L hL).nodeMap ^ deg).symm_apply_eq.mpr hfix_n.symm
  have hns_inj : ∀ a b, a < deg → b < deg →
      ((HL L hL).nodeMap.symm ^ a) qj = ((HL L hL).nodeMap.symm ^ b) qj → a = b := by
    intro a b ha hb heq
    by_contra hne_ab
    wlog hlt : a < b generalizing a b
    · exact this b a hb ha heq.symm (Ne.symm hne_ab) (by omega)
    have h1 : ((HL L hL).nodeMap.symm ^ a) (((HL L hL).nodeMap.symm ^ (b - a)) qj) =
        ((HL L hL).nodeMap.symm ^ b) qj := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
    have hfix' : ((HL L hL).nodeMap.symm ^ (b - a)) qj = qj :=
      ((HL L hL).nodeMap.symm ^ a).injective (h1.trans heq.symm)
    have hcle : (orbitMap (HL L hL).nodeMap.symm qj).ncard ≤ b - a :=
      card_orbit_le (HL L hL).nodeMap.symm (by omega) hfix'
    have horb_eq : orbitMap (HL L hL).nodeMap.symm qj = (HL L hL).node qj :=
      (HL L hL).nodeMap_permutes.orbitMap_symm qj
    rw [horb_eq] at hcle; omega
  have hfqjm1 : (HL L hL).faceMap qjm1 = qj := by
    rw [faceMap_HL_of_mem_face hL hFL ((hlp_iff qjm1).mp hqjm1_F)]
    have hmem : nextEl (listPairs F₀) qjm1 ∈ listPairs F :=
      (hlp_iff _).mpr (nextEl_mem_of_mem ((hlp_iff qjm1).mp hqjm1_F))
    have hfst : (nextEl (listPairs F₀) qjm1).1 = F[j]'hjk :=
      congrArg Prod.fst (nextElListPairsG hF₀nd ((hlp_iff qjm1).mp hqjm1_F))
    obtain ⟨a, ha, hea⟩ := List.mem_iff_getElem.mp hmem
    have haF : a < F.length := by rw [← listPairs_length]; exact ha
    have ea := hea.symm.trans (listPairs_getElem haF)
    have hab : a = j := (List.Nodup.getElem_inj_iff hFnd).mp ((congrArg Prod.fst ea).symm.trans
      hfst)
    subst hab; exact ea
  have hnqj : (HL L hL).nodeMap qj = dout' := by
    rw [← hfqjm1, nodeMap_faceMap_eq_edgeMap_HL hL, edgeMap_HL hL hqjm1_L]
  refine ⟨B, hB_ne, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq
    have := hns_inj (a + 1) (b + 1) (by have := List.mem_range.mp ha; omega)
      (by have := List.mem_range.mp hb; omega) heq
    omega
  · rw [List.head_eq_getElem_zero]
    simp only [B, List.getElem_map, List.getElem_range, Nat.zero_add, pow_one,
      nodeMap_symm_eq_faceMap_edgeMap_HL hL, edgeMap_HL hL hqj_L]
    rfl
  · rw [List.getLast_eq_getElem]
    simp only [B, hB_len, List.getElem_map, List.getElem_range]
    rw [show deg - 1 - 1 + 1 = deg - 1 by omega]
    apply (HL L hL).nodeMap.symm.injective
    rw [← Equiv.Perm.mul_apply, ← pow_succ', show deg - 1 + 1 = deg by omega, hfix_ns]
    show qj = (HL L hL).nodeMap.symm dout'
    rw [← hnqj, Equiv.symm_apply_apply]
  · intro t ht
    simp only [B, List.getElem_map, List.getElem_range]
    rw [show t + 1 + 1 = (t + 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have ht' : t < deg - 1 := List.mem_range.mp ht
    have hxm : ((HL L hL).nodeMap.symm ^ (t + 1)) qj ∈ (HL L hL).node qj := by
      change _ ∈ orbitMap (HL L hL).nodeMap qj
      rw [← (HL L hL).nodeMap_permutes.orbitMap_symm qj]; exact ⟨t + 1, rfl⟩
    have hxL : ((HL L hL).nodeMap.symm ^ (t + 1)) qj ∈ listOfDarts L :=
      (mem_darts_HL_iff hL).mp ((HL L hL).node_subset_darts hqj_D hxm)
    have hxfst : (((HL L hL).nodeMap.symm ^ (t + 1)) qj).1 = F[j]'hjk :=
      node_fst_eq hL hGN hqj_L hxm
    refine ⟨hxL, fun h => (List.mem_append.mp h).elim (fun hp => hfresh _ hp hxfst) (fun hF => ?_),
      hxfst⟩
    obtain ⟨a, ha, hea⟩ := List.mem_iff_getElem.mp hF
    have haF : a < F.length := by rw [← listPairs_length]; exact ha
    have ea := hea.symm.trans (listPairs_getElem haF)
    have hab : a = j := (List.Nodup.getElem_inj_iff hFnd).mp ((congrArg Prod.fst ea).symm.trans
      hxfst)
    subst hab
    have := hns_inj (t + 1) 0 (by omega) (by omega) (by simpa using ea)
    omega

/-! ## §2 Interval Partition Structural Lemmas (`buildIntervalsAux`) -/

theorem buildIntervalsAux_mem_spec
    {C : List ℕ} {k nv : ℕ} {cs_all : List (ℕ × ℕ)} :
    ∀ (cs : List (ℕ × ℕ)) (lastJ lastCi : ℕ),
      1 ≤ lastJ → lastJ < k → 1 ≤ lastCi → lastCi < C.length →
      (∀ t, lastJ < t → t < k → (t ∈ cs.map Prod.fst ↔ t ∈ cs_all.map Prod.fst)) →
      List.Pairwise (· < ·) (lastJ :: cs.map Prod.fst) →
      List.Pairwise (· < ·) (lastCi :: cs.map Prod.snd) →
      (∀ p ∈ cs, p.1 < k ∧ p.2 < C.length) →
      (∀ p ∈ cs, p ∈ cs_all) →
      ((lastJ = 1 ∧ lastCi = 1) ∨ (lastJ, lastCi) ∈ cs_all) →
      ∀ r ∈ buildIntervalsAux C cs lastJ lastCi (nv + (freshIndices cs_all (lastJ + 1)).length),
        lastCi ≤ r.iStart ∧ r.iStart < r.iEnd ∧ r.iEnd < C.length ∧
        lastJ ≤ r.jStart ∧ r.jStart < r.jEnd ∧ r.jEnd < k ∧
        ¬(r.jEnd = r.jStart + 1 ∧ r.iEnd = r.iStart + 1) ∧
        ((r.jStart = 1 ∧ r.iStart = 1) ∨ (r.jStart, r.iStart) ∈ cs_all) ∧
        (r.jEnd, r.iEnd) ∈ cs_all ∧
        (∀ t, r.jStart < t → t < r.jEnd → t ∉ cs_all.map Prod.fst) ∧
        (∀ i, r.iStart < i → i < r.iEnd → i ∉ cs.map Prod.snd) ∧
        r.vStart = nv + (freshIndices cs_all (r.jStart + 1)).length ∧
        r.hole = arcSlice C r.iStart r.iEnd ++ (freshRange r.vStart (r.jEnd - r.jStart - 1)).reverse
          := by
  intro cs; induction cs with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ r hr; simp [buildIntervalsAux] at hr
  | cons hd tl ih =>
    intro lastJ lastCi hlj1 hlj2 hlci1 hlci2 hagree hpwJ hpwCi hbd hsub hlast r hr
    rcases hd with ⟨j, ci⟩
    have hpwJ_c := List.pairwise_cons.mp hpwJ
    have hpwCi_c := List.pairwise_cons.mp hpwCi
    have hlj_lt : lastJ < j := hpwJ_c.1 j (by simp)
    have hlci_lt : lastCi < ci := hpwCi_c.1 ci (by simp)
    obtain ⟨hj_lt, hci_lt⟩ := hbd (j, ci) (List.mem_cons_self ..)
    have hno_between : ∀ t, lastJ < t → t < j → t ∉ cs_all.map Prod.fst := by
      intro t ht1 ht2 htin
      have htin' := (hagree t ht1 (by omega)).mpr htin
      simp only [List.map_cons, List.mem_cons] at htin'
      rcases htin' with rfl | htl
      · omega
      · have := (List.pairwise_cons.mp hpwJ_c.2).1 t htl; omega
    have hj_in_all : j ∈ cs_all.map Prod.fst := (hagree j hlj_lt hj_lt).mp (by simp)
    have hfresh_len_j : (freshIndices cs_all (j + 1)).length =
        (freshIndices cs_all (lastJ + 1)).length + (j - lastJ - 1) := by
      rw [freshIndices_len_step_contact hj_in_all]
      have h1 := freshIndices_len_between hlj1 hlj_lt hno_between (j - lastJ - 1) le_rfl
      rwa [show lastJ + 1 + (j - lastJ - 1) = j by omega] at h1
    simp only [buildIntervalsAux, List.mem_append] at hr
    rcases hr with hr1 | hr2
    · by_cases hseal : (j - lastJ - 1 == 0 && ci == lastCi + 1) = true
      · simp only [hseal, ↓reduceIte, List.not_mem_nil] at hr1
      · simp only [ite_eq_right_iff.mpr fun h => absurd h hseal, List.mem_singleton] at hr1
        subst hr1
        dsimp only
        refine ⟨le_rfl, hlci_lt, hci_lt, le_rfl, hlj_lt, hj_lt, ?_, hlast,
          hsub (j, ci) (List.mem_cons_self ..), hno_between, ?_, rfl, rfl⟩
        · intro ⟨h1, h2⟩; apply hseal; simp only [Bool.and_eq_true, beq_iff_eq]; omega
        · intro i hi1 hi2 hin
          simp only [List.map_cons, List.mem_cons] at hin
          rcases hin with rfl | htl
          · omega
          · have := (List.pairwise_cons.mp hpwCi_c.2).1 i htl; omega
    · have hnext_eq : nv + (freshIndices cs_all (lastJ + 1)).length + (j - lastJ - 1) =
          nv + (freshIndices cs_all (j + 1)).length := by omega
      rw [hnext_eq] at hr2
      have hagree' : ∀ t, j < t → t < k → (t ∈ tl.map Prod.fst ↔ t ∈ cs_all.map Prod.fst) := by
        intro t ht1 ht2; rw [← hagree t (by omega) ht2]; simp [show t ≠ j by omega]
      have hrec := ih j ci (by omega) hj_lt (by omega) hci_lt hagree' hpwJ_c.2 hpwCi_c.2
        (fun q hq => hbd q (List.mem_cons_of_mem _ hq))
        (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
        (Or.inr (hsub (j, ci) (List.mem_cons_self ..))) r hr2
      refine ⟨by omega, hrec.2.1, hrec.2.2.1, by omega, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1,
        hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.2.1,
        hrec.2.2.2.2.2.2.2.2.2.1, ?_, hrec.2.2.2.2.2.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.2.2.2.2.2⟩
      intro i hi1 hi2 hin
      simp only [List.map_cons, List.mem_cons] at hin
      rcases hin with rfl | htl
      · omega
      · exact hrec.2.2.2.2.2.2.2.2.2.2.1 i hi1 hi2 htl

theorem buildIntervalsAux_pairwise {C : List ℕ} :
    ∀ (cs : List (ℕ × ℕ)) (lastJ lastCi nextV : ℕ),
      List.Pairwise (· < ·) (lastJ :: cs.map Prod.fst) →
      List.Pairwise (· < ·) (lastCi :: cs.map Prod.snd) →
      (∀ r ∈ buildIntervalsAux C cs lastJ lastCi nextV,
        lastCi ≤ r.iStart ∧ r.iStart < r.iEnd ∧ lastJ ≤ r.jStart ∧ r.jStart < r.jEnd) ∧
      List.Pairwise (fun r₁ r₂ => r₁.iEnd ≤ r₂.iStart ∧ r₁.jEnd ≤ r₂.jStart)
        (buildIntervalsAux C cs lastJ lastCi nextV) := by
  intro cs; induction cs with
  | nil => intro _ _ _ _ _; simp [buildIntervalsAux]
  | cons hd tl ih =>
    intro lastJ lastCi nextV hpwJ hpwCi
    rcases hd with ⟨j, ci⟩
    have hpwJ_c := List.pairwise_cons.mp hpwJ
    have hpwCi_c := List.pairwise_cons.mp hpwCi
    have hlj_lt : lastJ < j := hpwJ_c.1 j (by simp)
    have hlci_lt : lastCi < ci := hpwCi_c.1 ci (by simp)
    obtain ⟨hbd_tl, hpw_tl⟩ := ih j ci (nextV + (j - lastJ - 1)) hpwJ_c.2 hpwCi_c.2
    simp only [buildIntervalsAux]
    by_cases hseal : (j - lastJ - 1 == 0 && ci == lastCi + 1) = true
    · simp only [hseal, ↓reduceIte, List.nil_append]
      exact ⟨fun r hr => let ⟨h1, h2, h3, h4⟩ := hbd_tl r hr; ⟨by omega, h2, by omega, h4⟩, hpw_tl⟩
    · simp only [ite_eq_right_iff.mpr fun h => absurd h hseal, List.singleton_append]
      refine ⟨fun r hr => ?_, List.pairwise_cons.mpr ⟨fun r hr => ?_, hpw_tl⟩⟩
      · rcases List.mem_cons.mp hr with rfl | htl
        · exact ⟨le_rfl, hlci_lt, le_rfl, hlj_lt⟩
        · have ⟨h1, h2, h3, h4⟩ := hbd_tl r htl; exact ⟨by omega, h2, by omega, h4⟩
      · have ⟨h1, _, h3, _⟩ := hbd_tl r hr; exact ⟨h1, h3⟩

theorem buildIntervalsAux_cover_i {C : List ℕ} {cs_all : List (ℕ × ℕ)} :
    ∀ (cs : List (ℕ × ℕ)) (lastJ lastCi nextV : ℕ),
      List.Pairwise (· < ·) (lastJ :: cs.map Prod.fst) →
      List.Pairwise (· < ·) (lastCi :: cs.map Prod.snd) →
      (∀ p ∈ cs, p ∈ cs_all) →
      ((lastJ = 1 ∧ lastCi = 1) ∨ (lastJ, lastCi) ∈ cs_all) →
      ∀ i, lastCi ≤ i → i < (if h : cs = [] then lastCi else (cs.getLast h).2) →
        (∃ r ∈ buildIntervalsAux C cs lastJ lastCi nextV, r.iStart ≤ i ∧ i < r.iEnd) ∨
        (∃ j, ((j = 1 ∧ i = 1) ∨ (j, i) ∈ cs_all) ∧ (j + 1, i + 1) ∈ cs_all) := by
  intro cs; induction cs with
  | nil => intro lastJ lastCi _ _ _ _ _ i h1 h2; simp at h2; omega
  | cons hd tl ih =>
    intro lastJ lastCi nextV hpwJ hpwCi hsub hlast i hi1 hi2
    rcases hd with ⟨j, ci⟩
    have hpwJ_c := List.pairwise_cons.mp hpwJ
    have hpwCi_c := List.pairwise_cons.mp hpwCi
    have hlj_lt : lastJ < j := hpwJ_c.1 j (by simp)
    have hlci_lt : lastCi < ci := hpwCi_c.1 ci (by simp)
    by_cases hlt_ci : i < ci
    · by_cases hseal : (j - lastJ - 1 == 0 && ci == lastCi + 1) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at hseal
        have hieq : i = lastCi := by omega
        have hjeq : j = lastJ + 1 := by omega
        have hcieq : ci = i + 1 := by omega
        right; refine ⟨lastJ, hieq ▸ hlast, hjeq ▸ hcieq ▸ hsub (j, ci) (List.mem_cons_self ..)⟩
      · left; refine ⟨⟨lastCi, ci, lastJ, j, nextV, arcSlice C lastCi ci ++ (freshRange nextV (j -
        lastJ - 1)).reverse⟩,
          ?_, hi1, hlt_ci⟩
        simp only [buildIntervalsAux, ite_eq_right_iff.mpr fun h => absurd h hseal,
          List.singleton_append, List.mem_cons, true_or]
    · have hi2' : i < (if h : tl = [] then ci else (tl.getLast h).2) := by
        cases tl with
        | nil => simp at hi2; omega
        | cons t0 ts =>
          simp only [List.cons_ne_nil, ↓reduceDIte] at hi2 ⊢
          rwa [List.getLast_cons (List.cons_ne_nil t0 ts)] at hi2
      have hrec := ih j ci (nextV + (j - lastJ - 1)) hpwJ_c.2 hpwCi_c.2
        (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
        (Or.inr (hsub (j, ci) (List.mem_cons_self ..))) i (by omega) hi2'
      rcases hrec with ⟨r, hr, hri1, hri2⟩ | hsealed
      · left; exact ⟨r, by simp only [buildIntervalsAux, List.mem_append]; right; exact hr, hri1,
        hri2⟩
      · right; exact hsealed

theorem buildIntervalsAux_cover_j {C : List ℕ} {cs_all : List (ℕ × ℕ)} :
    ∀ (cs : List (ℕ × ℕ)) (lastJ lastCi nextV : ℕ),
      List.Pairwise (· < ·) (lastJ :: cs.map Prod.fst) →
      List.Pairwise (· < ·) (lastCi :: cs.map Prod.snd) →
      (∀ p ∈ cs, p ∈ cs_all) →
      ((lastJ = 1 ∧ lastCi = 1) ∨ (lastJ, lastCi) ∈ cs_all) →
      ∀ j, lastJ ≤ j → j < (if h : cs = [] then lastJ else (cs.getLast h).1) →
        (∃ r ∈ buildIntervalsAux C cs lastJ lastCi nextV, r.jStart ≤ j ∧ j < r.jEnd) ∨
        (∃ i, ((j = 1 ∧ i = 1) ∨ (j, i) ∈ cs_all) ∧ (j + 1, i + 1) ∈ cs_all) := by
  intro cs; induction cs with
  | nil => intro lastJ lastCi _ _ _ _ _ j h1 h2; simp at h2; omega
  | cons hd tl ih =>
    intro lastJ lastCi nextV hpwJ hpwCi hsub hlast j hj1 hj2
    rcases hd with ⟨j1, ci⟩
    have hpwJ_c := List.pairwise_cons.mp hpwJ
    have hpwCi_c := List.pairwise_cons.mp hpwCi
    have hlj_lt : lastJ < j1 := hpwJ_c.1 j1 (by simp)
    have hlci_lt : lastCi < ci := hpwCi_c.1 ci (by simp)
    by_cases hlt_j1 : j < j1
    · by_cases hseal : (j1 - lastJ - 1 == 0 && ci == lastCi + 1) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at hseal
        have hjeq : j = lastJ := by omega
        have hj1eq : j1 = j + 1 := by omega
        have hcieq : ci = lastCi + 1 := by omega
        right; refine ⟨lastCi, hjeq ▸ hlast, hj1eq ▸ hcieq ▸ hsub (j1, ci) (List.mem_cons_self ..)⟩
      · left; refine ⟨⟨lastCi, ci, lastJ, j1, nextV, arcSlice C lastCi ci ++ (freshRange nextV (j1 -
        lastJ - 1)).reverse⟩,
          ?_, hj1, hlt_j1⟩
        simp only [buildIntervalsAux, ite_eq_right_iff.mpr fun h => absurd h hseal,
          List.singleton_append, List.mem_cons, true_or]
    · have hj2' : j < (if h : tl = [] then j1 else (tl.getLast h).1) := by
        cases tl with
        | nil => simp at hj2; omega
        | cons t0 ts =>
          simp only [List.cons_ne_nil, ↓reduceDIte] at hj2 ⊢
          rwa [List.getLast_cons (List.cons_ne_nil t0 ts)] at hj2
      have hrec := ih j1 ci (nextV + (j1 - lastJ - 1)) hpwJ_c.2 hpwCi_c.2
        (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
        (Or.inr (hsub (j1, ci) (List.mem_cons_self ..))) j (by omega) hj2'
      rcases hrec with ⟨r, hr, hrj1, hrj2⟩ | hsealed
      · left; exact ⟨r, by simp only [buildIntervalsAux, List.mem_append]; right; exact hr, hrj1,
        hrj2⟩
      · right; exact hsealed

/-! ## §3 Helper: `F` has no symmetric dart pair (`no_sym_in_face`) -/

theorem no_sym_in_face {F : List ℕ} (hnd : F.Nodup) (hk3 : 3 ≤ F.length) :
    ∀ d ∈ listPairs F, (d.2, d.1) ∉ listPairs F := by
  intro d hd hrev
  obtain ⟨i, hi, he1⟩ := List.mem_iff_getElem.mp hd
  obtain ⟨j, hj, he2⟩ := List.mem_iff_getElem.mp hrev
  have hiF : i < F.length := by rw [← listPairs_length]; exact hi
  have hjF : j < F.length := by rw [← listPairs_length]; exact hj
  have e1 := he1.symm.trans (listPairs_getElem hiF)
  have e2 := he2.symm.trans (listPairs_getElem hjF)
  have h1 : F[j]'hjF = F[(i + 1) % F.length]'(Nat.mod_lt _ (by omega)) :=
    (congrArg Prod.fst e2).symm.trans (congrArg Prod.snd e1)
  have h2 : F[i]'hiF = F[(j + 1) % F.length]'(Nat.mod_lt _ (by omega)) :=
    (congrArg Prod.fst e1).symm.trans (congrArg Prod.snd e2)
  have hj_eq : j = (i + 1) % F.length := (List.Nodup.getElem_inj_iff hnd).mp h1
  have hi_eq : i = (j + 1) % F.length := (List.Nodup.getElem_inj_iff hnd).mp h2
  have h2mod : (i + 2) % F.length = i := by
    have hadd : (i + 2) % F.length = ((i + 1) % F.length + 1) % F.length := by
      rw [show i + 2 = (i + 1) + 1 by omega, Nat.add_mod (i + 1) 1,
        Nat.add_mod ((i + 1) % F.length) 1, Nat.mod_mod]
    rw [hadd, ← hj_eq, ← hi_eq]
  by_cases hwrap : i + 2 < F.length
  · rw [Nat.mod_eq_of_lt hwrap] at h2mod; omega
  · have : (i + 2) % F.length = i + 2 - F.length := by
      have hsub : i + 2 = (i + 2 - F.length) + F.length := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

end Kepler.Text.Tame.Static
end
