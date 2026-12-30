/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayPentagonProfile

/-! Specialize the canonical key enumeration to patterns without leaves. -/

@[expose] public section

namespace EN.Certificate

/-- The admissible all-zero leaf assignment for this number of active vertices. -/
def zeroLeaves (n : Fin 6) : Leaves n :=
  ⟨fun _ => 0, by
    have hn := n.isLt
    simpa using (show n.val + 2 ≤ 7 by omega)⟩

/-- Check that every active position has zero attached leaves. -/
def leavesAreZero {n : Fin 6} (l : Leaves n) : Bool :=
  (List.ofFn fun i => (l.val i).val).all (· == 0)

theorem leafList_zero (n : Fin 6) :
    (leafList n).filter leavesAreZero = [zeroLeaves n] := by
  revert n
  decide +kernel

/-- At size seven the size bound forces every position to be active. -/
theorem leafList_seven : leafList (5 : Fin 6) = [zeroLeaves 5] := by
  decide +kernel

/-- Read the sorted numbers of the two marked edges after the given relabeling. -/
def zeroMarkPair {n : Fin 6} {m : ActiveMask n} (p q : Mark m) (s : CompactAction) :
    ℕ × ℕ :=
  let edge (r : Mark m) := pairNumber (n.val + 2) s.images[r.val.1.val]! s.images[r.val.2.val]!
  (min (edge p) (edge q), max (edge p) (edge q))

/-- Enumerate canonical pattern keys with zero leaves for the active mask. -/
def compactZeroKeysOfMask {n : Fin 6} (m : ActiveMask n) (actions : List CompactAction) :
    List PatternKey :=
  if (graphFromMask (n.val + 2) m.val).Connected then
    (markList m).flatMap fun p => (markList m).filterMap fun q =>
      let a := LabelledPattern.pairIndex p.val.1 p.val.2
      let b := LabelledPattern.pairIndex q.val.1 q.val.2
      if a ≤ b ∧ actions.all (fun s =>
        let (c, d) := zeroMarkPair p q s
        decide (a < c ∨ a = c ∧ b ≤ d)) then
        some ⟨n.val + 2, m.val, a, b, Array.ofFn (fun _ : Fin (n.val + 2) => 0)⟩
      else none
  else []

theorem compactZeroKeysOfMask_eq {n : Fin 6} (m : ActiveMask n) (actions : List CompactAction) :
    compactZeroKeysOfMask m actions = compactPentagonKeysOfMask m actions := by
  unfold compactZeroKeysOfMask compactPentagonKeysOfMask compactKeysOfMask
  split <;> rename_i hc
  · simp only [List.filter_flatMap]
    apply List.flatMap_congr
    intro p _
    rw [List.filterMap_eq_flatMap_toList]
    apply List.flatMap_congr
    intro q _
    let a := LabelledPattern.pairIndex p.val.1 p.val.2
    let b := LabelledPattern.pairIndex q.val.1 q.val.2
    let f (l : Leaves n) : Option PatternKey :=
      let T : LabelledPattern (n.val + 2) := ⟨m, p.val, q.val, l.val⟩
      if a ≤ b ∧ actions.all (fun s => decide (keyWithMask T m (Equiv.refl _) ≤ compactKey T s))
        then
        some ⟨n.val + 2, m.val, a, b, Array.ofFn fun i => (l.val i).val⟩
      else none
    change _ = ((leafList n).filterMap f).filter _
    have hf : ((leafList n).filterMap f).filter (fun key => key.leaves.toList.all (· == 0)) =
        ((leafList n).filter leavesAreZero).filterMap f := by
      rw [List.filter_filterMap, List.filterMap_filter]
      apply List.filterMap_congr rfl
      intro l _
      unfold f
      dsimp only
      split <;> simp [Option.filter, leavesAreZero, Array.toList_ofFn]
    rw [hf, leafList_zero]
    let T : LabelledPattern (n.val + 2) := ⟨m, p.val, q.val, (zeroLeaves n).val⟩
    by_cases hab : a ≤ b
    · have h (s : CompactAction) :
          (keyWithMask T m (Equiv.refl _) ≤ compactKey T s) ↔
            (a < (zeroMarkPair p q s).1 ∨ a = (zeroMarkPair p q s).1 ∧
              b ≤ (zeroMarkPair p q s).2) := by
        let c := (zeroMarkPair p q s).1
        let d := (zeroMarkPair p q s).2
        let l := List.ofFn (fun _ : Fin (n.val + 2) => (0 : ℕ))
        change m.val :: min a b :: max a b :: l ≤ m.val :: c :: d :: l ↔ _
        rw [min_eq_left hab, max_eq_right hab]
        rw [le_iff_lt_or_eq]
        change (List.Lex (· < ·) (m.val :: a :: b :: l) (m.val :: c :: d :: l) ∨
          m.val :: a :: b :: l = m.val :: c :: d :: l) ↔ _
        have hl : ¬ List.Lex (· < ·) l l := lt_irrefl l
        simp only [List.cons_lex_cons_iff, List.cons.injEq, lt_irrefl, false_or,
          true_and, hl, and_false, or_false, c, d]
        rw [Nat.le_iff_lt_or_eq]
        tauto
      have hall : (actions.all fun s => decide (keyWithMask T m (Equiv.refl _) ≤ compactKey T s)) =
          (actions.all fun s => decide (a < (zeroMarkPair p q s).1 ∨ a = (zeroMarkPair p q s).1 ∧
            b ≤ (zeroMarkPair p q s).2)) := by
        congr
        funext s
        exact decide_eq_decide.mpr (h s)
      simp only [List.filterMap_cons, List.filterMap_nil]
      change (if a ≤ b ∧ (actions.all fun s => decide (a < (zeroMarkPair p q s).1 ∨
          a = (zeroMarkPair p q s).1 ∧ b ≤ (zeroMarkPair p q s).2)) = true
        then some (⟨n.val + 2, m.val, a, b, Array.ofFn (fun _ : Fin (n.val + 2) => 0)⟩ : PatternKey)
        else none).toList =
        (if a ≤ b ∧ (actions.all fun s => decide
          (keyWithMask T m (Equiv.refl _) ≤ compactKey T s)) = true
        then some (⟨n.val + 2, m.val, a, b, Array.ofFn (fun _ : Fin (n.val + 2) => 0)⟩ : PatternKey)
        else none).toList
      rw [hall]
    · simp [f, a, b] at hab ⊢
      simp [hab]
  · simp

theorem compactKeysOfMask_seven_eq {m : ActiveMask 5} (actions : List CompactAction) :
    compactKeysOfMask m actions = compactZeroKeysOfMask m actions := by
  rw [compactZeroKeysOfMask_eq]
  unfold compactPentagonKeysOfMask
  symm
  apply List.filter_eq_self.mpr
  intro key hk
  unfold compactKeysOfMask at hk
  split at hk
  · simp only [leafList_seven, List.mem_flatMap] at hk
    obtain ⟨p, _, q, _, hl⟩ := hk
    simp only [List.mem_filterMap, List.mem_singleton] at hl
    obtain ⟨l, rfl, hl⟩ := hl
    split at hl
    · injection hl with he
      rw [← he]
      simp [zeroLeaves]
    · simp at hl
  · simp at hk

end EN.Certificate

namespace EN.Certificate

/-- The first two varying coordinates of a key determine the comparison
unless the two marked pairs tie. Only in that case are the leaves relevant. -/
theorem markPrefix_le (v a b c d : ℕ) (u w : List ℕ) :
    (v :: a :: b :: u ≤ v :: c :: d :: w) ↔
      (a < c ∨ a = c ∧ b ≤ d) ∧ (a = c ∧ b = d → u ≤ w) := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq (a := u)]
  change (List.Lex (· < ·) (v :: a :: b :: u) (v :: c :: d :: w) ∨
    v :: a :: b :: u = v :: c :: d :: w) ↔
    (a < c ∨ a = c ∧ b ≤ d) ∧ (a = c ∧ b = d → List.Lex (· < ·) u w ∨ u = w)
  simp only [List.cons_lex_cons_iff, List.cons.injEq, lt_irrefl, false_or, true_and]
  by_cases hac : a = c
  · subst c
    by_cases hbd : b = d
    · subst d
      simp
    · simp [hbd, Nat.le_iff_lt_or_eq]
  · simp [hac]

/-- Check that a relabeling does not improve the ordered pair of marked edge numbers. -/
def markPrefixOK {n : Fin 6} {m : ActiveMask n} (p q : Mark m) (a b : ℕ)
    (s : CompactAction) : Bool :=
  let (c, d) := zeroMarkPair p q s
  decide (a < c ∨ a = c ∧ b ≤ d)

/-- Check whether a relabeling leaves the ordered marked edge numbers unchanged. -/
def markPrefixTie {n : Fin 6} {m : ActiveMask n} (p q : Mark m) (a b : ℕ)
    (s : CompactAction) : Bool :=
  let (c, d) := zeroMarkPair p q s
  decide (a = c ∧ b = d)

/-- Compare the leaf counts to their relabeling when the marked edge numbers tie. -/
def leafSuffixOK {n : Fin 6} (l : Leaves n) (s : CompactAction) : Bool :=
  decide (List.ofFn (fun i => (l.val i).val) ≤
    List.ofFn (fun i : Fin (n.val + 2) => (l.val (Fin.ofNat _ s.inverse[i.val]!)).val))

/-- Discard losing pairs once for the whole leaf list. For a winning pair,
only actions fixing the sorted pair must act on the leaf list. -/
def groupedMaskKeys {n : Fin 6} (m : ActiveMask n) (actions : List CompactAction) :
    List PatternKey :=
  if (graphFromMask (n.val + 2) m.val).Connected then
    (markList m).flatMap fun p => (markList m).flatMap fun q =>
      let a := LabelledPattern.pairIndex p.val.1 p.val.2
      let b := LabelledPattern.pairIndex q.val.1 q.val.2
      if a ≤ b ∧ actions.all (markPrefixOK p q a b) then
        let ties := actions.filter (markPrefixTie p q a b)
        (leafList n).filterMap fun l =>
          if ties.all (leafSuffixOK l) then
            some ⟨n.val + 2, m.val, a, b, Array.ofFn (fun i => (l.val i).val)⟩
          else none
      else []
  else []

theorem compactKeysOfMask_grouped {n : Fin 6} (m : ActiveMask n) (actions : List CompactAction) :
    compactKeysOfMask m actions = groupedMaskKeys m actions := by
  unfold compactKeysOfMask groupedMaskKeys
  split
  · apply List.flatMap_congr
    intro p _
    apply List.flatMap_congr
    intro q _
    let a := LabelledPattern.pairIndex p.val.1 p.val.2
    let b := LabelledPattern.pairIndex q.val.1 q.val.2
    let T (l : Leaves n) : LabelledPattern (n.val + 2) := ⟨m, p.val, q.val, l.val⟩
    let ties := actions.filter (markPrefixTie p q a b)
    have h (l : Leaves n) :
        (a ≤ b ∧ (actions.all fun s => decide
          (keyWithMask (T l) m (Equiv.refl _) ≤ compactKey (T l) s)) = true) ↔
        (a ≤ b ∧ actions.all (markPrefixOK p q a b) = true) ∧ ties.all (leafSuffixOK l) = true := by
      by_cases hab : a ≤ b
      · have hkey (s : CompactAction) :
            keyWithMask (T l) m (Equiv.refl _) ≤ compactKey (T l) s ↔
            markPrefixOK p q a b s = true ∧ (markPrefixTie p q a b s = true → leafSuffixOK l s =
              true) := by
          let c := (zeroMarkPair p q s).1
          let d := (zeroMarkPair p q s).2
          let u := List.ofFn (fun i => (l.val i).val)
          let v := List.ofFn (fun i : Fin (n.val + 2) => (l.val (Fin.ofNat _ s.inverse[i.val
            ]!)).val)
          change m.val :: min a b :: max a b :: u ≤ m.val :: c :: d :: v ↔ _
          rw [min_eq_left hab, max_eq_right hab, markPrefix_le]
          simp only [markPrefixOK, markPrefixTie, leafSuffixOK, decide_eq_true_eq]
          rfl
        simp only [hab, true_and, List.all_eq_true, decide_eq_true_eq, hkey, ties, List.mem_filter]
        exact ⟨fun h => ⟨fun s hs => (h s hs).1, fun s hs => (h s hs.1).2 hs.2⟩,
          fun h s hs => ⟨h.1 s hs, fun ht => h.2 s ⟨hs, ht⟩⟩⟩
      · simp [hab]
    let value (l : Leaves n) : PatternKey := ⟨n.val + 2, m.val, a, b, Array.ofFn (fun i =>
      (l.val i).val)⟩
    change (leafList n).filterMap (fun l => if a ≤ b ∧ (actions.all fun s => decide
        (keyWithMask (T l) m (Equiv.refl _) ≤ compactKey (T l) s)) = true then some (value l)
          else none) =
      if a ≤ b ∧ actions.all (markPrefixOK p q a b) = true then
        (leafList n).filterMap (fun l => if ties.all (leafSuffixOK l) then some (value l) else none)
      else []
    split
    · rename_i he
      apply List.filterMap_congr rfl
      intro l _
      simp only [h]
      simp only [and_iff_right he]
    · rename_i he
      simp only [h, he, false_and, ite_false]
      simp
  · rfl

/-- For a complete graph, every permutation fixes the mask. -/
theorem compactStabilizer_complete {n : Fin 6} (m : ActiveMask n)
    (hc : ∀ i j, maskAdj m i j = decide (i ≠ j)) :
    compactStabilizer m = (permList n).map compactAction := by
  have hm (s : Equiv.Perm (Fin (n.val + 2))) : permuteMask m s = m := by
    apply mask_eq_of_adj_eq (S := dummy (permuteMask m s)) (T := dummy m)
    funext i j
    change maskAdj (permuteMask m s) i j = maskAdj m i j
    rw [permuteMask_adj, hc, hc]
    simp
  unfold compactStabilizer
  rw [fastStabilizer_eq]
  apply congrArg (List.map compactAction)
  apply List.filter_eq_self.mpr
  intro s _
  exact beq_iff_eq.mpr ((permuteMaskFast_eq m s).trans (hm s))

end EN.Certificate
