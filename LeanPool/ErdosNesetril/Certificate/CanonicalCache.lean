/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.TypedEnumeration
public import Std.Data.HashMap

/-! A table of graph representatives and their stabilizers. It permits
canonicalization without checking every permutation on each individual
degree extension or flag gluing. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

/-- The permutations of the active vertices for the given size index. -/
abbrev Perm (n : Fin 6) := Equiv.Perm (Fin (n.val + 2))

/-- Data stored for an active graph mask. The permutation sends the chosen
representative to that mask. -/
structure MaskEntry (n : Fin 6) where
  /-- The canonical mask for this isomorphism class. -/
  representative : ActiveMask n
  /-- The permutation taking the representative to the indexed mask. -/
  permutation : Perm n
  /-- The stabilizer of the representative mask. -/
  automorphisms : List (Perm n)

/-- The map from labelled active masks to their representative data. -/
abbrev MaskCache (n : Fin 6) := Std.HashMap (ActiveMask n) (MaskEntry n)

/-- Pair the relabelled masks of a representative with their permutations. -/
def relabelledAt {n : Fin 6} (ps : List (PreparedPermutation n)) (r : ActiveMask n) :
    List (ActiveMask n × Perm n) :=
  ps.map fun p => (preparedMask r p, p.permutation)

/-- Build the cache entries for each relabelled copy of an active representative. -/
def entriesAt {n : Fin 6} (ps : List (PreparedPermutation n)) (r : ActiveMask n) :
    List (ActiveMask n × MaskEntry n) :=
  let relabelled := relabelledAt ps r
  let automorphisms := (relabelled.filter (fun (m, _) => m == r)).map Prod.snd
  relabelled.map fun (m, p) => (m, ⟨r, p, automorphisms⟩)

private theorem entriesAt_as_permutations (n : Fin 6) (r : ActiveMask n) :
    entriesAt (preparedPermutations n) r =
      (permList n).map fun p => (permuteMaskFast r p, ⟨r, p, stabilizer r⟩) := by
  unfold entriesAt
  have he : relabelledAt (preparedPermutations n) r =
      (permList n).map (fun p => (permuteMaskFast r p, p)) := by
    unfold relabelledAt preparedPermutations
    rw [List.map_map]
    apply List.map_congr_left
    intro p _
    change (preparedMask r ⟨p, _, rfl⟩, p) = _
    rw [preparedMask_eq, permuteMaskFast_eq]
  dsimp only
  rw [he]
  simp [List.filter_map, List.map_map, Function.comp_def, stabilizer]

/-- Store a relabelled mask and its canonical representative data in the cache. -/
def addEntry {n : Fin 6} (cache : MaskCache n)
    (entry : ActiveMask n × MaskEntry n) : MaskCache n :=
  cache.insert entry.1 entry.2

/-- Compute the representative cache by traversing verified mask orbits. -/
def maskCache (n : Fin 6) : MaskCache n :=
  let ps := preparedPermutations n
  (graphRepresentatives n).foldl (fun state r => (entriesAt ps r).foldl addEntry state) ∅

private theorem maskCache_eq_fold (n : Fin 6) :
    maskCache n = ((graphRepresentatives n).flatMap (entriesAt (preparedPermutations n))).foldl
      addEntry ∅ := by
  simp [maskCache, List.foldl_flatMap]

/-- A representative entry with the correct permutation and complete stabilizer. -/
def SoundEntry {n : Fin 6} (m : ActiveMask n) (e : MaskEntry n) : Prop :=
  e.representative ∈ graphRepresentatives n ∧ permuteMask e.representative e.permutation = m ∧
    e.automorphisms = stabilizer e.representative

private theorem entryAt_sound {n : Fin 6} (r : ActiveMask n) (hr : r ∈ graphRepresentatives n)
    (p : ActiveMask n × MaskEntry n) (hp : p ∈ entriesAt (preparedPermutations n) r) :
      SoundEntry p.1 p.2 := by
  rw [entriesAt_as_permutations] at hp
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨hr, (permuteMaskFast_eq r s).symm, rfl⟩

private theorem fold_entry_sound {n : Fin 6} (entries : List (ActiveMask n × MaskEntry n))
    (hs : ∀ p ∈ entries, SoundEntry p.1 p.2) (cache : MaskCache n)
    (hc : ∀ (m : ActiveMask n) (e : MaskEntry n), cache[m]? = some e → SoundEntry m e) :
    ∀ (m : ActiveMask n) (e : MaskEntry n), (entries.foldl addEntry cache)[m]? = some e →
      SoundEntry m e := by
  induction entries generalizing cache with
  | nil => exact hc
  | cons p ps ih =>
    apply ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
    intro m e he
    by_cases hm : p.1 = m
    · have hep : p.2 = e := by
        simpa [addEntry, Std.HashMap.getElem?_insert, hm] using he
      rw [← hep, ← hm]
      exact hs p (List.mem_cons_self ..)
    · apply hc m e
      simpa [addEntry, Std.HashMap.getElem?_insert, hm] using he

private theorem fold_entry_contains {n : Fin 6} (entries : List (ActiveMask n × MaskEntry n))
    (cache : MaskCache n) (m : ActiveMask n)
    (hm : m ∈ cache ∨ ∃ p ∈ entries, p.1 = m) :
    m ∈ entries.foldl addEntry cache := by
  induction entries generalizing cache with
  | nil => simpa using hm
  | cons p ps ih =>
    apply ih
    rcases hm with hm | ⟨q, hq, hqm⟩
    · exact Or.inl (by simp [addEntry, Std.HashMap.mem_insert, hm])
    · rcases List.mem_cons.mp hq with he | hq
      · exact Or.inl (by simp [addEntry, Std.HashMap.mem_insert, ← hqm, he])
      · exact Or.inr ⟨q, hq, hqm⟩

/-- Every lookup returns a verified representative, relabelling, and
complete stabilizer. -/
theorem maskCache_sound (n : Fin 6) (m : ActiveMask n) (e : MaskEntry n)
    (h : (maskCache n)[m]? = some e) :
    e.representative ∈ graphRepresentatives n ∧ permuteMask e.representative e.permutation = m ∧
      e.automorphisms = stabilizer e.representative := by
  rw [maskCache_eq_fold] at h
  refine fold_entry_sound _ ?_ ∅ (fun m e h => by simp at h) m e h
  intro p hp
  obtain ⟨r, hr, hentry⟩ := List.mem_flatMap.mp hp
  exact entryAt_sound r hr p hentry

/-- Every supported graph mask has an entry in the computed cache. -/
theorem maskCache_contains (n : Fin 6) (m : ActiveMask n) : m ∈ maskCache n := by
  rw [maskCache_eq_fold]
  apply fold_entry_contains
  obtain ⟨r, hr, p, hp⟩ := (representativeMasks_spec n).1 m
  have hr' : r ∈ graphRepresentatives n := by rw [graphRepresentatives_eq]; exact hr
  refine Or.inr ⟨(permuteMaskFast r p, ⟨r, p, stabilizer r⟩),
    List.mem_flatMap.mpr ⟨r, hr', by
      rw [entriesAt_as_permutations]
      exact List.mem_map.mpr ⟨p, mem_permList n p, rfl⟩⟩, ?_⟩
  exact (permuteMaskFast_eq r p).trans hp

theorem listMinimum_spec {A : Type*} [LinearOrder A] (xs : List A) (initial : A) :
    (xs.foldl min initial ∈ initial :: xs) ∧
      ∀ x ∈ initial :: xs, xs.foldl min initial ≤ x := by
  induction xs generalizing initial with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hmem, hmin⟩ := ih (min initial x)
    simp only [List.foldl_cons]
    constructor
    · rcases List.mem_cons.mp hmem with h | h
      · rcases min_choice initial x with h' | h'
        · exact List.mem_cons.mpr (Or.inl (h.trans h'))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (h.trans h'))))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (hmin _ (List.mem_cons_self ..)).trans (min_le_left _ _)
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact (hmin _ (List.mem_cons_self ..)).trans (min_le_right _ _)
        · exact hmin _ (List.mem_cons_of_mem _ hy)

/-- The permutations carrying the representative to the mask described by this cache entry. -/
def coset {n : Fin 6} (e : MaskEntry n) : List (Perm n) :=
  e.automorphisms.map fun p => e.permutation.symm.trans p

/-- Canonicalize a labelled graph key using one cache lookup and its
stabilizer. -/
def cachedKey {n : Fin 6} (cache : MaskCache n) (T : LabelledPattern (n.val + 2)) :
    Option (List Nat) := do
  let e ← cache[T.mask]?
  let key := keyWithMask T e.representative
  return ((coset e).map key).foldl min (key e.permutation.symm)

private theorem key_head_le {n : Fin 6} (T : LabelledPattern (n.val + 2)) (p q : Perm n)
    (h : T.key p ≤ T.key q) : permuteMask T.mask p ≤ permuteMask T.mask q := by
  rw [key_cons T p, key_cons T q] at h
  change (permuteMask T.mask p).val ≤ (permuteMask T.mask q).val
  rcases lt_or_eq_of_le h with h | h
  · exact List.head_le_of_lt h
  · exact (congrArg (List.headD · 0) h).le

/-- The cached key and the minimum over all permutations agree. -/
theorem cachedKey_eq (n : Fin 6) (T : LabelledPattern (n.val + 2)) :
    cachedKey (maskCache n) T = some (T.key (canonicalPerm T)) := by
  obtain ⟨e, he⟩ : ∃ e, (maskCache n)[T.mask]? = some e := by
    have h := (Std.HashMap.mem_iff_isSome_getElem?).mp (maskCache_contains n T.mask)
    exact Option.isSome_iff_exists.mp h
  obtain ⟨hr, hp, hauto⟩ := maskCache_sound n T.mask e he
  have hminRep := (representativeMasks_spec n).2 e.representative (graphRepresentatives_eq n ▸ hr)
  have hback : permuteMask T.mask e.permutation.symm = e.representative := by
    rw [← hp, permuteMask_trans, Equiv.self_trans_symm, permuteMask_refl]
  have hbest : permuteMask T.mask (canonicalPerm T) = e.representative := by
    apply le_antisymm
    · rw [← hback]
      exact key_head_le T _ _ (canonicalPerm_min T _)
    · rw [← hp, permuteMask_trans]
      exact hminRep _
  have hcoset : canonicalPerm T ∈ coset e := by
    unfold coset
    refine List.mem_map.mpr ⟨e.permutation.trans (canonicalPerm T), ?_, ?_⟩
    · rw [hauto, mem_stabilizer, ← permuteMask_trans, hp]
      exact hbest
    · rw [← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans]
  unfold cachedKey
  rw [he]
  have heq (p : Perm n) (hm : p ∈ coset e) : keyWithMask T e.representative p = T.key p := by
    apply keyWithMask_eq
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
    rw [← permuteMask_trans, hback]
    rw [hauto, mem_stabilizer] at hs
    exact hs
  have hm : (coset e).map (keyWithMask T e.representative) = (coset e).map T.key :=
    List.map_congr_left heq
  change some (((coset e).map (keyWithMask T e.representative)).foldl min
    (keyWithMask T e.representative e.permutation.symm)) = _
  rw [hm, keyWithMask_eq _ _ _ hback]
  apply congrArg some
  obtain ⟨hmem, hmin⟩ := listMinimum_spec ((coset e).map T.key) (T.key e.permutation.symm)
  apply le_antisymm
  · exact hmin _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hcoset, rfl⟩))
  · rcases List.mem_cons.mp hmem with h | h
    · rw [h]
      exact canonicalPerm_min T _
    · obtain ⟨p, _, hp⟩ := List.mem_map.mp h
      rw [← hp]
      exact canonicalPerm_min T _

/-- The certificate tuple read from the minimum label key. -/
def cachedSerialize {n : Fin 6} (cache : MaskCache n) (T : LabelledPattern (n.val + 2)) :
    Option PatternKey := do
  match ← cachedKey cache T with
  | m :: p :: q :: leaves => some ⟨n.val + 2, m, p, q, leaves.toArray⟩
  | _ => none

/-- The efficient lookup produces the serialization of the verified
canonical representative. -/
theorem cachedSerialize_eq {n : Fin 6} (T : LabelledPattern (n.val + 2))
    (hs : n.val + 2 + ∑ i, (T.leaves i).val ≤ 7) (hc : T.activeConnected)
    (hp : T.adjacent T.firstMark.1 T.firstMark.2 = true)
    (hq : T.adjacent T.secondMark.1 T.secondMark.2 = true) :
    cachedSerialize (maskCache n) T = some (serialize (canonicalPattern T hs hc hp hq)) := by
  unfold cachedSerialize
  rw [cachedKey_eq]
  have hk : (canonicalData T).key (Equiv.refl _) = T.key (canonicalPerm T) := by
    unfold canonicalData
    rw [relabel_key, Equiv.trans_refl]
  rw [← hk, key_refl _ (canonicalData_valid T hs hc hp hq).2.2.2.2.2.2.1]
  have hl (f : Fin (n.val + 2) → Nat) : (List.ofFn f).toArray = Array.ofFn f := by
    exact List.toArray_eq_iff.mpr Array.toList_ofFn.symm
  simp only [bind, Option.bind, List.cons_append, List.nil_append, hl, serialize,
    canonicalPattern, Pattern.data]


end EN.Certificate
