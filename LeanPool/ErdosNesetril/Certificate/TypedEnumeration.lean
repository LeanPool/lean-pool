/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.MaskEncoding
public import LeanPool.ErdosNesetril.Certificate.FlagDecode

/-! A proof-producing enumeration of the canonical reduced patterns. It
first chooses a minimum graph mask and then minimizes the mark and leaf
coordinates over the stabilizer of that mask. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

local notation "pairIndex" => LabelledPattern.pairIndex

/-- The finite set of active positions at the given size index. -/
abbrev A (n : Fin 6) := Fin (n.val + 2)

/-- Enumerate all permutations of the active positions. -/
def permList (n : Fin 6) : List (Equiv.Perm (A n)) :=
  permsOfList (List.finRange (n.val + 2))

theorem mem_permList (n : Fin 6) (s : Equiv.Perm (A n)) : s ∈ permList n :=
  mem_permsOfList_of_mem (fun i _ => List.mem_finRange i)

/-- The typed permutation operation computed by remapping set bits. -/
def permuteMaskFast {n : Fin 6} (m : ActiveMask n) (p : Equiv.Perm (A n)) : ActiveMask n :=
  ⟨remapMask (Relabelling.ofPerm (pairs (n.val + 2)) p).pairImages m.val, by
    rw [remapMask_eq]
    exact (permuteMask m p).isLt⟩

theorem permuteMaskFast_eq {n : Fin 6} (m : ActiveMask n) (p : Equiv.Perm (A n)) :
    permuteMaskFast m p = permuteMask m p := Fin.ext (remapMask_eq m p)

/-- Precompute each permutation's bit-index map once per size. -/
structure PreparedPermutation (n : Fin 6) where
  /-- The permutation on active vertices. -/
  permutation : Equiv.Perm (A n)
  /-- The precomputed images of the encoded unordered pairs. -/
  pairImages : Array Nat
  correct : pairImages = (Relabelling.ofPerm (pairs (n.val + 2)) permutation).pairImages

/-- Enumerate the active permutations with their precomputed mask-position maps. -/
def preparedPermutations (n : Fin 6) : List (PreparedPermutation n) :=
  (permList n).map fun p => ⟨p, _, rfl⟩

/-- Apply a prepared permutation to an encoded adjacency mask. -/
def preparedMask {n : Fin 6} (m : ActiveMask n) (p : PreparedPermutation n) : ActiveMask n :=
  ⟨remapMask p.pairImages m.val, by
    rw [p.correct, remapMask_eq]
    exact (permuteMask m p.permutation).isLt⟩

theorem preparedMask_eq {n : Fin 6} (m : ActiveMask n) (p : PreparedPermutation n) :
    preparedMask m p = permuteMask m p.permutation := by
  apply Fin.ext
  change remapMask p.pairImages m.val = _
  rw [p.correct, remapMask_eq]

/-- The smallest adjacency mask from each graph isomorphism class. -/
def graphRepresentatives (n : Fin 6) : List (ActiveMask n) :=
  let ps := preparedPermutations n
  denseOrbitRepresentatives (fun m => ps.map (preparedMask m)) (List.finRange _)

theorem graphRepresentatives_eq (n : Fin 6) :
    graphRepresentatives n = representativeMasks n := by
  unfold graphRepresentatives representativeMasks
  rw [denseOrbitRepresentatives_eq]
  congr 1
  funext m
  simp only [maskOrbit, preparedPermutations, List.map_map, permList]
  apply List.map_congr_left
  intro p _
  exact preparedMask_eq m ⟨p, _, rfl⟩

/-- Enumerate the permutations fixing the active adjacency mask. -/
def stabilizer {n : Fin 6} (m : ActiveMask n) : List (Equiv.Perm (A n)) :=
  (permList n).filter (fun p => permuteMaskFast m p == m)

theorem mem_stabilizer {n : Fin 6} (m : ActiveMask n) (p : Equiv.Perm (A n)) :
    p ∈ stabilizer m ↔ permuteMask m p = m := by
  simp [stabilizer, mem_permList, permuteMaskFast_eq]

/-- The lexicographic pattern key calculated for a particular mask and relabeling. -/
def keyWithMask {n : Fin 6} (T : LabelledPattern (n.val + 2)) (m : ActiveMask n)
    (p : Equiv.Perm (A n)) : List Nat :=
  let a := LabelledPattern.pairIndex (p T.firstMark.1) (p T.firstMark.2)
  let b := LabelledPattern.pairIndex (p T.secondMark.1) (p T.secondMark.2)
  [m.val, min a b, max a b] ++ List.ofFn (fun i => (T.leaves (p.symm i)).val)

theorem keyWithMask_eq {n : Fin 6} (T : LabelledPattern (n.val + 2)) (m : ActiveMask n)
    (p : Equiv.Perm (A n)) (h : permuteMask T.mask p = m) : keyWithMask T m p = T.key p := by
  rw [← h, key_cons]
  rfl

/-- Filter a supplied permutation list to the actions fixing this mask. -/
def stabilizerFrom {n : Fin 6} (m : ActiveMask n) (ps : List (PreparedPermutation n)) :
    List (Equiv.Perm (A n)) :=
  (ps.filter (fun p => preparedMask m p == m)).map PreparedPermutation.permutation

theorem stabilizerFrom_eq {n : Fin 6} (m : ActiveMask n) :
    stabilizerFrom m (preparedPermutations n) = stabilizer m := by
  unfold stabilizerFrom preparedPermutations stabilizer
  rw [List.filter_map, List.map_map]
  have equivTest (p : Equiv.Perm (A n)) :
      (preparedMask m ⟨p, _, rfl⟩ == m) = (permuteMaskFast m p == m) := by
    rw [preparedMask_eq, permuteMaskFast_eq]
  change (List.filter (fun p => preparedMask m ⟨p, _, rfl⟩ == m) (permList n)).map id = _
  simp only [equivTest, List.map_id]

/-- The labelled pattern with the given mask and zero leaf and mark data. -/
def blank {n : Fin 6} (m : ActiveMask n) : LabelledPattern (n.val + 2) :=
  ⟨m, (0, 0), (0, 0), fun _ => 0⟩

/-- An ordered choice of endpoints representing an active edge of the mask. -/
abbrev Mark {n : Fin 6} (m : ActiveMask n) :=
  {p : A n × A n // p.1 < p.2 ∧ maskAdj m p.1 p.2 = true}

/-- Enumerate the active edges usable as distinguished marks. -/
def markList {n : Fin 6} (m : ActiveMask n) : List (Mark m) :=
  (List.finRange (n.val + 2)).flatMap fun i =>
    (List.finRange (n.val + 2)).filterMap fun j =>
      if h : i < j ∧ maskAdj m i j = true then some ⟨(i, j), h⟩ else none

private theorem mem_markList {n : Fin 6} (m : ActiveMask n) (p : Mark m) :
    p ∈ markList m := by
  apply List.mem_flatMap.mpr
  refine ⟨p.val.1, List.mem_finRange _, List.mem_filterMap.mpr ?_⟩
  refine ⟨p.val.2, List.mem_finRange _, ?_⟩
  rcases p with ⟨p, hp⟩
  simp [hp]

/-- The bounded vectors of leaf counts for the active positions. -/
abbrev Leaves (n : Fin 6) :=
  {l : A n → Fin 6 // (n.val + 2) + ∑ i, (l i).val ≤ 7}

theorem leafValues_sum {n : Fin 6} (f : A n → Nat) :
    (List.ofFn f).sum = ∑ i, f i := by
  exact List.sum_ofFn

/-- Convert a bounded enumerated list of leaf counts to its finite indexed representation. -/
def leafCase (n : Fin 6) (v : List Nat)
    (h : v ∈ leafVectors (n.val + 2) (7 - (n.val + 2))) : Leaves n := by
  obtain ⟨hlen, hsum⟩ := mem_leafVectors_iff.mp h
  let f (i : A n) : Nat := v[i.val]'(hlen.symm ▸ i.isLt)
  have hf : List.ofFn f = v := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hj
      simp only [List.getElem_ofFn, f]
  have hs : (∑ i, f i) = v.sum := by rw [← leafValues_sum f, hf]
  have him (i : A n) : f i < 6 := by
    have hterm : f i ≤ ∑ j, f j := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    rw [hs] at hterm
    omega
  refine ⟨fun i => ⟨f i, him i⟩, ?_⟩
  change n.val + 2 + ∑ i, f i ≤ 7
  rw [hs]
  have := n.isLt
  omega

/-- Enumerate the admissible leaf count assignments for the given active size. -/
def leafList (n : Fin 6) : List (Leaves n) :=
  (leafVectors (n.val + 2) (7 - (n.val + 2))).attach.map (fun v => leafCase n v.val v.property)

private theorem mem_leafList (n : Fin 6) (l : Leaves n) : l ∈ leafList n := by
  let values := List.ofFn fun i => (l.val i).val
  have hvalues : values ∈ leafVectors (n.val + 2) (7 - (n.val + 2)) := by
    apply mem_leafVectors_iff.mpr
    simp only [values, List.length_ofFn, leafValues_sum, true_and]
    exact Nat.le_sub_of_add_le' l.property
  refine List.mem_map.mpr ⟨⟨values, hvalues⟩, List.mem_attach _ _, ?_⟩
  apply Subtype.ext
  funext i
  apply Fin.ext
  simp only [leafCase, values, List.getElem_ofFn]

theorem min_key_of_stabilizer {n : Fin 6} (T : LabelledPattern (n.val + 2))
    (hmask : ∀ p : Equiv.Perm (A n), T.mask ≤ permuteMask T.mask p)
    (hkey : ∀ p ∈ stabilizer T.mask, T.key (Equiv.refl _) ≤ T.key p) :
    ∀ p : Equiv.Perm (A n), T.key (Equiv.refl _) ≤ T.key p := by
  intro p
  rcases lt_or_eq_of_le (hmask p) with hp | hp
  · rw [key_cons T (Equiv.refl _), key_cons T p, permuteMask_refl]
    exact le_of_lt (List.Lex.rel hp)
  · exact hkey p ((mem_stabilizer T.mask p).mpr hp.symm)

theorem keyOnStabilizer_iff {n : Fin 6} (T : LabelledPattern (n.val + 2))
    (s : Equiv.Perm (A n)) (hs : s ∈ stabilizer T.mask) :
    keyWithMask T T.mask (Equiv.refl _) ≤ keyWithMask T T.mask s ↔
      T.key (Equiv.refl _) ≤ T.key s := by
  rw [keyWithMask_eq _ _ _ (permuteMask_refl _), keyWithMask_eq _ _ _ ((mem_stabilizer _ _).mp hs)]

/-- Enumerate the valid canonical patterns having the given active mask. -/
def patternsOfMask {n : Fin 6} (m : ActiveMask n) (autos : List (Equiv.Perm (A n)))
    (hautos : autos = stabilizer m) (hmask : ∀ p : Equiv.Perm (A n), m ≤ permuteMask m p) : List
      Pattern :=
  if hconn : (graphFromMask (n.val + 2) m.val).Connected then
    let marks := markList m
    let leaves := leafList n
    marks.flatMap fun p => marks.flatMap fun q => leaves.filterMap fun l =>
      let T : LabelledPattern (n.val + 2) := ⟨m, p.val, q.val, l.val⟩
      if hord : pairIndex p.val.1 p.val.2 ≤ pairIndex q.val.1 q.val.2 then
        if hkey : autos.all (fun s => decide
          (keyWithMask T m (Equiv.refl _) ≤ keyWithMask T m s)) = true then
          some ⟨⟨n, T⟩, l.property, (maskGraph_connected m).mp hconn,
            p.property.1, p.property.2, q.property.1, q.property.2,
            hord, min_key_of_stabilizer T hmask (fun s hs =>
              (keyOnStabilizer_iff T s hs).mp (of_decide_eq_true
                (List.all_eq_true.mp hkey s (hautos.symm ▸ hs))))⟩
        else none
      else none
  else []

/-- The verified finite universe of reduced patterns. -/
def patternsAt (n : Fin 6) : List Pattern :=
  let ps := preparedPermutations n
  (graphRepresentatives n).attach.flatMap fun m =>
    patternsOfMask m.val (stabilizerFrom m.val ps) (stabilizerFrom_eq m.val)
      ((representativeMasks_spec n).2 m.val (graphRepresentatives_eq n ▸ m.property))

theorem mem_patternsOfMask {n : Fin 6} (T : LabelledPattern (n.val + 2)) (ht : T.valid)
    (autos : List (Equiv.Perm (A n))) (hautos : autos = stabilizer T.mask)
    (hmask : ∀ p : Equiv.Perm (A n), T.mask ≤ permuteMask T.mask p) :
    (⟨⟨n, T⟩, ht⟩ : Pattern) ∈ patternsOfMask T.mask autos hautos hmask := by
  unfold patternsOfMask
  have hc : (graphFromMask (n.val + 2) T.mask.val).Connected :=
    (maskGraph_connected T.mask).mpr ht.2.1
  rw [dite_eq_left hc]
  let p : Mark T.mask := ⟨T.firstMark, ht.2.2.1, ht.2.2.2.1⟩
  let q : Mark T.mask := ⟨T.secondMark, ht.2.2.2.2.1, ht.2.2.2.2.2.1⟩
  let l : Leaves n := ⟨T.leaves, ht.1⟩
  refine List.mem_flatMap.mpr ⟨p, mem_markList _ _, List.mem_flatMap.mpr
    ⟨q, mem_markList _ _, List.mem_filterMap.mpr ⟨l, mem_leafList _ _, ?_⟩⟩⟩
  have hkey : ∀ s ∈ stabilizer T.mask, T.key (Equiv.refl _) ≤ T.key s :=
    fun s _ => ht.2.2.2.2.2.2.2 s
  dsimp only
  have hord := ht.2.2.2.2.2.2.1
  simp only [p, q, l, dite_eq_left hord]
  have hdata : (⟨T.mask, T.firstMark, T.secondMark, T.leaves⟩ : LabelledPattern (n.val + 2)) = T
    := by
    cases T
    rfl
  have htest : ∀ s ∈ autos,
      keyWithMask (⟨T.mask, T.firstMark, T.secondMark, T.leaves⟩ :
        LabelledPattern (n.val + 2)) T.mask (Equiv.refl _) ≤
      keyWithMask ⟨T.mask, T.firstMark, T.secondMark, T.leaves⟩ T.mask s := by
    rw [hautos]
    intro s hs
    simpa only [hdata] using (keyOnStabilizer_iff T s hs).mpr (hkey s hs)
  have hchecked : autos.all (fun s =>
      decide (keyWithMask (⟨T.mask, T.firstMark, T.secondMark, T.leaves⟩ :
        LabelledPattern (n.val + 2)) T.mask (Equiv.refl _) ≤
      keyWithMask ⟨T.mask, T.firstMark, T.secondMark, T.leaves⟩ T.mask s)) = true :=
    List.all_eq_true.mpr (fun s hs => decide_eq_true (htest s hs))
  rw [dite_eq_left hchecked]

/-- Every canonical pattern occurs in the enumeration at its active size. -/
theorem mem_patternsAt (K : Pattern) : K ∈ patternsAt K.val.1 := by
  obtain ⟨⟨n, T⟩, ht⟩ := K
  have hm : T.mask ∈ graphRepresentatives n := by
    rw [graphRepresentatives_eq]
    exact valid_mask_rep T ht
  exact List.mem_flatMap.mpr ⟨⟨T.mask, hm⟩, List.mem_attach _ _, mem_patternsOfMask T ht _ _ _⟩

/-- Enumerate the full type of canonical reduced patterns. -/
def verifiedPatterns : List Pattern :=
  (List.finRange 6).flatMap patternsAt

theorem mem_verifiedPatterns (K : Pattern) : K ∈ verifiedPatterns :=
  List.mem_flatMap.mpr ⟨K.val.1, List.mem_finRange _, mem_patternsAt K⟩

/-- A computable enumeration with a proof that every pattern occurs. -/
@[instance_reducible] def verifiedPatternFintype : Fintype Pattern :=
  ⟨verifiedPatterns.toFinset, fun K => List.mem_toFinset.mpr (mem_verifiedPatterns K)⟩

end EN.Certificate
