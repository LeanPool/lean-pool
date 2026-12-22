/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.Pentagon
public import LeanPool.ErdosNesetril.Certificate.ReplayPatternCatalogue
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys
public import Mathlib.Data.List.Sort

/-! Check the pentagon patterns from ordered colour classes. Each mask is
compared using the fingerprint already checked on the graph catalogue. -/

@[expose] public section

namespace EN.Certificate

/-- Nondecreasing lists of pentagon colours with the given lower bound. -/
def increasingColourings (lower : Fin 5) : ℕ → List (List (Fin 5))
  | 0 => [[]]
  | k + 1 => ((List.finRange 5).filter (fun c => decide (lower ≤ c))).flatMap fun c =>
      (increasingColourings c k).map (c :: ·)

theorem mem_increasingColourings (l : List (Fin 5)) (lower : Fin 5)
    (h : l.Pairwise (· ≤ ·)) (hl : ∀ x ∈ l, lower ≤ x) :
    l ∈ increasingColourings lower l.length := by
  induction l generalizing lower with
  | nil => simp [increasingColourings]
  | cons x xs ih =>
    apply List.mem_flatMap.mpr
    refine ⟨x, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (hl x (by simp))⟩,
      List.mem_map.mpr ⟨xs, ?_, rfl⟩⟩
    exact ih x (List.pairwise_cons.mp h).2 (List.pairwise_cons.mp h).1

theorem exists_sortedColours {a : ℕ} (φ : Fin a → Fin 5) :
    ∃ p : Equiv.Perm (Fin a), (List.ofFn (fun i => φ (p i))).Pairwise (· ≤ ·) := by
  let l := (List.finRange a).mergeSort (fun i j => decide (φ i ≤ φ j))
  have hp : l.Perm (List.finRange a) := List.mergeSort_perm _ _
  have hn : l.Nodup := hp.nodup_iff.mpr (List.nodup_finRange _)
  have hm (v : Fin a) : v ∈ l := hp.mem_iff.mpr (List.mem_finRange _)
  have hlen : l.length = a := hp.length_eq.trans List.length_finRange
  let p := (finCongr hlen.symm).trans (hn.getEquivOfForallMemList _ hm)
  refine ⟨p, ?_⟩
  have hsort : l.Pairwise (fun i j => φ i ≤ φ j) := by
    have ht (i j k : Fin a) : decide (φ i ≤ φ j) = true → decide (φ j ≤ φ k) = true →
        decide (φ i ≤ φ k) = true := by
      simp only [decide_eq_true_eq]
      exact fun a b => a.trans b
    have hl (i j : Fin a) : (decide (φ i ≤ φ j) || decide (φ j ≤ φ i)) = true := by
      simp [le_total]
    simpa using (List.pairwise_mergeSort ht hl (List.finRange a))
  rw [List.pairwise_iff_getElem] at hsort ⊢
  intro i j hi hj hij
  simp only [List.getElem_ofFn] at *
  exact hsort i j (by simpa [hlen] using hi) (by simpa [hlen] using hj) hij

/-- Encode the active adjacency induced by one assignment to pentagon classes. -/
def pentagonMaskOf {n : Fin 6} (φ : Fin (n.val + 2) → Fin 5) : ActiveMask n :=
  encodeMaskFast n (fun i j => pentagonAdjacency (φ i) (φ j))

theorem pentagonMaskOf_perm {n : Fin 6} (φ : Fin (n.val + 2) → Fin 5)
    (p : Equiv.Perm (Fin (n.val + 2))) :
    permuteMask (pentagonMaskOf φ) p = pentagonMaskOf (fun i => φ (p.symm i)) := by
  apply mask_eq_of_adj_eq (S := dummy (permuteMask (pentagonMaskOf φ) p))
    (T := dummy (pentagonMaskOf (fun i => φ (p.symm i))))
  funext i j
  change maskAdj (permuteMask (pentagonMaskOf φ) p) i j =
    maskAdj (pentagonMaskOf (fun i => φ (p.symm i))) i j
  rw [permuteMask_adj]
  have ha (ψ : Fin (n.val + 2) → Fin 5) (i j) :
      maskAdj (pentagonMaskOf ψ) i j = pentagonAdjacency (ψ i) (ψ j) := by
    unfold pentagonMaskOf maskAdj
    rw [encodeMaskFast_eq]
    exact Stability.encodeMask_correct _ (fun _ _ => by simp [pentagonAdjacency, or_comm])
      (fun k => by
        have hdiag : ∀ x : Fin 5, pentagonAdjacency x x = false := by decide
        exact hdiag (ψ k)) _ _
  rw [ha, ha]

/-- All candidate pentagon graph fingerprints, using only ordered colourings. -/
def pentagonFingerprints (n : Fin 6) : List ℕ :=
  (increasingColourings 0 (n.val + 2)).map fun l =>
    maskFingerprint (pentagonMaskOf (fun i => l[i.val]?.getD 0) (n := n))

theorem pentagonFingerprint_mem {n : Fin 6} (φ : Fin (n.val + 2) → Fin 5) :
    maskFingerprint (pentagonMaskOf φ (n := n)) ∈ pentagonFingerprints n := by
  obtain ⟨p, hp⟩ := exists_sortedColours φ
  let ψ := fun i => φ (p i)
  have hm : List.ofFn ψ ∈ increasingColourings 0 (n.val + 2) := by
    simpa only [List.length_ofFn] using mem_increasingColourings (List.ofFn ψ) 0 hp (fun _ _ =>
      Fin.zero_le _)
  apply List.mem_map.mpr
  refine ⟨List.ofFn ψ, hm, ?_⟩
  have hread : (fun i : Fin (n.val + 2) => (List.ofFn ψ)[i.val]?.getD 0) = ψ := by
    funext i
    have hi : i.val < (List.ofFn ψ).length := List.length_ofFn.symm ▸ i.isLt
    rw [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]
  rw [hread]
  simpa only [Equiv.symm_symm, pentagonMaskOf_perm] using
    (maskFingerprint_perm (pentagonMaskOf φ (n := n)) p.symm)

theorem permuteMask_exists_of_fingerprint {n : Fin 6} (catalogue : ReplayCatalogue n)
    (hinj : Set.InjOn maskFingerprint {m | m ∈ catalogue.masks})
    (m r : ActiveMask n) (h : maskFingerprint m = maskFingerprint r) : ∃ p, permuteMask m p = r
      := by
  obtain ⟨a, ha, p, rfl⟩ := catalogue.cover m
  obtain ⟨b, hb, q, rfl⟩ := catalogue.cover r
  simp only [maskFingerprint_perm] at h
  have he : a = b := hinj ha hb h
  subst b
  refine ⟨p.symm.trans q, ?_⟩
  rw [permuteMask_trans, ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]

theorem pentagonFingerprints_iff {n : Fin 6} (catalogue : ReplayCatalogue n)
    (hinj : Set.InjOn maskFingerprint {m | m ∈ catalogue.masks}) (m : ActiveMask n) :
    maskFingerprint m ∈ pentagonFingerprints n ↔ m ∈ pentagonMaskTable (n.val + 2) := by
  unfold pentagonMaskTable
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hm
    obtain ⟨l, _, hl⟩ := List.mem_map.mp hm
    let φ : Fin (n.val + 2) → Fin 5 := fun i => l[i.val]?.getD 0
    obtain ⟨p, hp⟩ := permuteMask_exists_of_fingerprint catalogue hinj (pentagonMaskOf φ) m hl
    exact ⟨fun i => φ (p.symm i), by rw [← hp, pentagonMaskOf_perm, pentagonMaskOf,
      encodeMaskFast_eq]⟩
  · rintro ⟨φ, rfl⟩
    simpa only [pentagonMaskOf, encodeMaskFast_eq] using pentagonFingerprint_mem (n := n) φ

/-- Filter graph representatives by the staged fingerprint tables. -/
def pentagonMasksWith {n : Fin 6} (masks : List (ActiveMask n)) (scores pentagons : List ℕ) :
    List (ActiveMask n) :=
  (masks.zip scores).filterMap fun (m, score) => if pentagons.contains score then some m else none

theorem pentagonMasksWith_eq {n : Fin 6} (catalogue : ReplayCatalogue n)
    (hinj : Set.InjOn maskFingerprint {m | m ∈ catalogue.masks}) (scores pentagons : List ℕ)
    (hscores : catalogue.masks.map maskFingerprint = scores)
    (hpentagons : pentagonFingerprints n = pentagons) :
    pentagonMasksWith catalogue.masks scores pentagons =
      catalogue.masks.filter fun m => decide (m ∈ pentagonMaskTable (n.val + 2)) := by
  subst scores pentagons
  unfold pentagonMasksWith
  have hFilter (masks : List (ActiveMask n)) :
      (masks.zip (masks.map maskFingerprint)).filterMap
        (fun (m, score) => if (pentagonFingerprints n).contains score then some m else none) =
      masks.filter (fun m => (pentagonFingerprints n).contains (maskFingerprint m)) := by
    induction masks with
    | nil => rfl
    | cons m ms ih =>
      by_cases hm : (pentagonFingerprints n).contains (maskFingerprint m) = true
      · simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, List.filter_cons, hm,
          ↓reduceIte, ih]
      · have hfalse := Bool.eq_false_iff.mpr hm
        simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, List.filter_cons, hfalse,
          Bool.false_eq_true, ↓reduceIte, ih]
  rw [hFilter]
  apply List.filter_congr
  intro m _
  rw [Bool.eq_iff_iff, List.contains_iff_mem, pentagonFingerprints_iff catalogue hinj,
    decide_eq_true_eq]

/-- A pentagon key has no inactive positions. -/
def compactPentagonKeysOfMask {n : Fin 6} (m : ActiveMask n) (actions : List CompactAction) :
    List PatternKey :=
  (compactKeysOfMask m actions).filter fun p => p.leaves.toList.all (· == 0)

/-- Enumerate the canonical pattern keys for masks admitting a pentagon assignment. -/
def compactPentagonCatalogue {n : Fin 6} (masks : List (ActiveMask n)) : List PatternKey :=
  masks.flatMap fun m => compactPentagonKeysOfMask m (compactStabilizer m)

theorem compactPentagonCatalogue_length {n : Fin 6} (masks : List (ActiveMask n)) :
    (compactPentagonCatalogue masks).length =
      (masks.map fun m => (compactPentagonKeysOfMask m (compactStabilizer m)).length).sum := by
  induction masks with
  | nil => rfl
  | cons m ms ih =>
    simp only [compactPentagonCatalogue, List.flatMap_cons, List.length_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

theorem pentagon_mem_compactCatalogue {n : Fin 6} (catalogue : ReplayCatalogue n)
    (masks : List (ActiveMask n))
    (hmasks : masks = catalogue.masks.filter fun m => decide (m ∈ pentagonMaskTable (n.val + 2)))
    (T : LabelledPattern (n.val + 2)) (ht : T.valid)
    (h : (⟨⟨n, T⟩, ht⟩ : Pattern) ∈ P5) :
    serialize (⟨⟨n, T⟩, ht⟩ : Pattern) ∈ compactPentagonCatalogue masks := by
  have hT : T.mask ∈ catalogue.masks :=
    minMask_mem catalogue.masks catalogue.cover catalogue.minimum T.mask (valid_mask_min T ht)
  have hP := (mem_P5_iff_mask (⟨⟨n, T⟩, ht⟩ : Pattern)).1 h
  have hmem : T.mask ∈ masks := by
    rw [hmasks]
    exact List.mem_filter.mpr ⟨hT, decide_eq_true hP.2⟩
  apply List.mem_flatMap.mpr
  refine ⟨T.mask, hmem, List.mem_filter.mpr ⟨?_, ?_⟩⟩
  · rw [compactKeysOfMask_eq _ (catalogue.minimum T.mask hT) _ rfl]
    exact List.mem_map.mpr ⟨_, mem_patternsOfMask T ht _ _ _, rfl⟩
  · simp only [serialize, Pattern.data, Array.toList_ofFn, List.all_eq_true]
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    rw [hP.1 i]
    rfl

end EN.Certificate
