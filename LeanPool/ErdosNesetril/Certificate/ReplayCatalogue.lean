/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayWitness

/-! An exhaustive check for a graph catalogue can use one-vertex extensions
of the previous catalogue. This avoids checking all labelled graphs at the
largest size. -/

@[expose] public section

namespace EN.Certificate

/-- The next active-size index when one additional active vertex fits. -/
abbrev Next (n : Fin 6) (h : n.val + 1 < 6) : Fin 6 := ⟨n.val + 1, h⟩

/-- Extend an active mask adjacency by the new vertex's given neighbour signature. -/
def extensionAdj {n : Fin 6} (m : ActiveMask n) (s : Fin (n.val + 2) → Bool)
    (i j : Fin (n.val + 2) ⊕ Fin 1) : Bool :=
  match i, j with
  | .inl i, .inl j => maskAdj m i j
  | .inl i, .inr _ => s i
  | .inr _, .inl j => s j
  | .inr _, .inr _ => false

private theorem extensionAdj_symm {n : Fin 6} (m : ActiveMask n) (s : Fin (n.val + 2) → Bool)
    (i j : Fin (n.val + 2) ⊕ Fin 1) : extensionAdj m s i j = extensionAdj m s j i := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      let pattern : LabelledPattern (n.val + 2) := ⟨m, (0, 0), (0, 0), fun _ => 0⟩
      exact adjacent_comm pattern i j
    | inr j => rfl
  | inr i => cases j <;> rfl

private theorem extensionAdj_loopless {n : Fin 6} (m : ActiveMask n) (s : Fin (n.val + 2) → Bool)
    (i : Fin (n.val + 2) ⊕ Fin 1) : extensionAdj m s i i = false := by
  cases i <;> simp [extensionAdj, maskAdj, LabelledPattern.adjacent]

/-- Add the last vertex with the specified neighbourhood among the old vertices. -/
def extensionMask {n : Fin 6} (h : n.val + 1 < 6) (m : ActiveMask n)
    (s : Fin (n.val + 2) → Bool) : ActiveMask (Next n h) :=
  encodeMaskFast (Next n h) fun i j => extensionAdj m s (finSumFinEquiv.symm i)
    (finSumFinEquiv.symm j)

private theorem extensionMask_adj {n : Fin 6} (h : n.val + 1 < 6) (m : ActiveMask n)
    (s : Fin (n.val + 2) → Bool) (i j : Fin (n.val + 2) ⊕ Fin 1) :
    maskAdj (extensionMask h m s)
      (finSumFinEquiv (m := n.val + 2) (n := 1) i)
      (finSumFinEquiv (m := n.val + 2) (n := 1) j) = extensionAdj m s i j := by
  rw [extensionMask, encodeMaskFast_eq]
  let e : Fin (n.val + 2) ⊕ Fin 1 ≃ Fin ((Next n h).val + 2) := finSumFinEquiv
  have he := Stability.encodeMask_correct (n := Next n h)
    (fun i j => extensionAdj m s (e.symm i) (e.symm j))
    (fun _ _ => extensionAdj_symm m s _ _) (fun _ => extensionAdj_loopless m s _) (e i) (e j)
  simpa only [Equiv.symm_apply_apply, e, maskAdj, LabelledPattern.adjacent] using he

/-- Scan all possible extensions of the previously verified representatives. -/
def extensionMasks {n : Fin 6} (h : n.val + 1 < 6) (old : List (ActiveMask n)) :
    List (ActiveMask (Next n h)) :=
  old.flatMap fun m => (signatureList (n.val + 2)).map (extensionMask h m)

theorem extensionMasks_flatten {n : Fin 6} (h : n.val + 1 < 6)
    (parts : List (List (ActiveMask n))) :
    extensionMasks h parts.flatten = (parts.map (extensionMasks h)).flatten := by
  induction parts with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatten_cons, List.map_cons, extensionMasks, List.flatMap_append] at ih ⊢
    rw [ih]

/-- A candidate list meets every orbit under renumbering of the vertices. -/
def MaskCover {n : Fin 6} (xs : List (ActiveMask n)) : Prop :=
  ∀ m, ∃ r ∈ xs, ∃ p, permuteMask r p = m

theorem twoVertexMaskCover : MaskCover (n := 0) [0, 1] := by
  intro m
  refine ⟨m, ?_, Equiv.refl _, permuteMask_refl _⟩
  fin_cases m <;> decide

theorem extensionMasks_cover {n : Fin 6} (h : n.val + 1 < 6) (old : List (ActiveMask n))
    (hcover : MaskCover old) : MaskCover (extensionMasks h old) := by
  intro m
  let a (i j : Fin (n.val + 2)) := maskAdj m i.castSucc j.castSucc
  let restricted : ActiveMask n := Stability.encodeMask a
  obtain ⟨r, hr, p, hp⟩ := hcover restricted
  let s (i : Fin (n.val + 2)) := maskAdj m (p i).castSucc (Fin.last _)
  let e : Fin (n.val + 2) ⊕ Fin 1 ≃ Fin ((Next n h).val + 2) := finSumFinEquiv
  let P := (e.symm.trans (Equiv.sumCongr p (Equiv.refl _))).trans e
  refine ⟨extensionMask h r s, List.mem_flatMap.mpr ⟨r, hr,
    List.mem_map.mpr ⟨s, mem_signatureList s, rfl⟩⟩, P, ?_⟩
  have hm : ∀ i j : Fin (n.val + 2), maskAdj r i j = a (p i) (p j) := by
    intro i j
    have henc := Stability.encodeMask_correct a
      (fun i j => adjacent_comm (⟨m, (0, 0), (0, 0), fun _ => 0⟩ : LabelledPattern _) _ _)
      (fun i => by simp [a, maskAdj, LabelledPattern.adjacent]) (p i) (p j)
    change maskAdj (Stability.encodeMask a : ActiveMask n) (p i) (p j) = a (p i) (p j) at henc
    rw [← henc, ← show permuteMask r p = Stability.encodeMask a from hp, permuteMask_adj]
    simp
  apply mask_eq_of_adj_eq
    (S := ⟨permuteMask (extensionMask h r s) P, (0, 0), (0, 0), fun _ => 0⟩)
    (T := ⟨m, (0, 0), (0, 0), fun _ => 0⟩)
  funext i j
  obtain ⟨i, rfl⟩ := (e.trans P).surjective i
  obtain ⟨j, rfl⟩ := (e.trans P).surjective j
  change maskAdj (permuteMask (extensionMask h r s) P) (P (e i)) (P (e j)) =
    maskAdj m (P (e i)) (P (e j))
  rw [permuteMask_adj, P.symm_apply_apply, P.symm_apply_apply, extensionMask_adj]
  have he (i : Fin (n.val + 2) ⊕ Fin 1) : P (e i) = e (Equiv.sumCongr p (Equiv.refl _) i) := by
    simp [P]
  rw [he, he]
  cases i with
  | inl i =>
    cases j with
    | inl j => exact hm i j
    | inr j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
  | inr i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    cases j with
    | inl j =>
      exact adjacent_comm (⟨m, (0, 0), (0, 0), fun _ => 0⟩ : LabelledPattern _) _ _
    | inr j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp [extensionAdj, maskAdj, LabelledPattern.adjacent]

/-- A smaller list covers all graphs if each candidate in a covering list
has a verified relabelling to a member of the smaller list. -/
theorem maskCover_of_candidates {n : Fin 6} (candidates representatives : List (ActiveMask n))
    (hc : MaskCover candidates)
    (hwitness : ∀ m ∈ candidates, ∃ r ∈ representatives, ∃ p, permuteMask r p = m) :
    MaskCover representatives := by
  intro m
  obtain ⟨c, hmem, p, hp⟩ := hc m
  obtain ⟨r, hr, q, hq⟩ := hwitness c hmem
  exact ⟨r, hr, q.trans p, by rw [← permuteMask_trans, hq, hp]⟩

/-- Verify one entry of the map from extension candidates to representatives. -/
def maskWitnessOK {n : Fin 6} (c r : ActiveMask n) (p : ReplayPermutation) : Bool :=
  (p.decode n).any fun σ => permuteMaskFast r σ == c

theorem maskWitnessOK_exists {n : Fin 6} (c r : ActiveMask n) (p : ReplayPermutation)
    (h : maskWitnessOK c r p = true) : ∃ σ, permuteMask r σ = c := by
  unfold maskWitnessOK at h
  cases hp : p.decode n with
  | none => simp [hp] at h
  | some σ => exact ⟨σ, by simpa [hp, permuteMaskFast_eq] using h⟩

/-- One extension candidate names its representative and the relabelling. -/
structure MaskWitness where
  /-- The mask number of the claimed canonical representative. -/
  representative : ℕ
  /-- The permutation data identifying the mask with its representative. -/
  relabelling : ReplayPermutation

/-- Check that the witness permutation sends the mask to its claimed representative. -/
def checkMaskWitness {n : Fin 6} (reps : Array (ActiveMask n))
    (c : ActiveMask n) (w : MaskWitness) : Bool :=
  reps[w.representative]?.any fun r => maskWitnessOK c r w.relabelling

/-- Check that every candidate has a supplied witness, in candidate order. -/
def maskCatalogueOK {n : Fin 6} (reps : Array (ActiveMask n))
    (candidates : List (ActiveMask n)) (witnesses : List MaskWitness) : Bool :=
  (candidates.length == witnesses.length) &&
    (candidates.zip witnesses).all fun (c, w) => checkMaskWitness reps c w

private theorem maskCatalogue_entry {n : Fin 6} (reps : Array (ActiveMask n))
    (candidates : List (ActiveMask n)) (witnesses : List MaskWitness)
    (hlen : candidates.length = witnesses.length)
    (h : (candidates.zip witnesses).all (fun (c, w) => checkMaskWitness reps c w) = true)
    (c : ActiveMask n) (hc : c ∈ candidates) : ∃ r ∈ reps.toList, ∃ p, permuteMask r p = c := by
  induction candidates generalizing witnesses with
  | nil => simp at hc
  | cons a as ih =>
    cases witnesses with
    | nil => simp at hlen
    | cons w ws =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hc with he | hm
      · subst c
        unfold checkMaskWitness at h
        cases hr : reps[w.representative]? with
        | none => simp [hr] at h
        | some r =>
          refine ⟨r, ?_, maskWitnessOK_exists a r w.relabelling ?_⟩
          · obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.mp hr
            rw [← he]
            simp
          · simpa only [hr, Option.any_some] using h.1
      · exact ih ws hlen h.2 hm

theorem maskCatalogueOK_cover {n : Fin 6} (reps : Array (ActiveMask n))
    (candidates : List (ActiveMask n)) (witnesses : List MaskWitness)
    (hc : MaskCover candidates) (h : maskCatalogueOK reps candidates witnesses = true) :
    MaskCover reps.toList := by
  obtain ⟨hlen, hall⟩ := Bool.and_eq_true_iff.mp h
  exact maskCover_of_candidates candidates reps.toList hc
    (maskCatalogue_entry reps candidates witnesses (eq_of_beq hlen) hall)

/-- Combine independent checks on successive parts of an extension catalogue. -/
theorem maskCatalogueChunks_cover {n : Fin 6} (reps : Array (ActiveMask n))
    (candidates : List (List (ActiveMask n))) (witnesses : List (List MaskWitness))
    (hc : MaskCover candidates.flatten)
    (h : List.Forall₂ (fun cs ws => maskCatalogueOK reps cs ws = true) candidates witnesses) :
    MaskCover reps.toList := by
  apply maskCover_of_candidates _ _ hc
  clear hc
  induction h with
  | nil => simp
  | @cons cs ws css wss hentry _ ih =>
    intro c hc
    rcases List.mem_append.mp hc with hhere | hlater
    · obtain ⟨hlen, hall⟩ := Bool.and_eq_true_iff.mp hentry
      exact maskCatalogue_entry reps cs ws (eq_of_beq hlen) hall c hhere
    · exact ih c hlater

/-- Check that a representative is the least mask in its orbit. -/
def replayMinimumMask {n : Fin 6} (m : ActiveMask n) : Bool :=
  (preparedPermutations n).all fun p => decide (m ≤ preparedMask m p)

theorem replayMinimumMask_sound {n : Fin 6} (m : ActiveMask n)
    (h : replayMinimumMask m = true) (p : Equiv.Perm (Fin (n.val + 2))) :
    m ≤ permuteMask m p := by
  let prep : PreparedPermutation n := ⟨p, _, rfl⟩
  have hm : prep ∈ preparedPermutations n := List.mem_map.mpr ⟨p, mem_permList n p, rfl⟩
  have hp := of_decide_eq_true (List.all_eq_true.mp h prep hm)
  rwa [preparedMask_eq] at hp

/-- Construct the canonical patterns from a separately verified graph
catalogue. Each stabilizer is calculated once for its graph mask. -/
def replayPatternsAt {n : Fin 6} (masks : List (ActiveMask n))
    (hmin : ∀ m ∈ masks, ∀ p, m ≤ permuteMask m p) : List Pattern :=
  let ps := preparedPermutations n
  masks.attach.flatMap fun m =>
    patternsOfMask m.val (stabilizerFrom m.val ps) (stabilizerFrom_eq m.val) (hmin m.val m.property)

theorem mem_replayPatternsAt {n : Fin 6} (masks : List (ActiveMask n))
    (hmin : ∀ m ∈ masks, ∀ p, m ≤ permuteMask m p) (hc : MaskCover masks)
    (T : LabelledPattern (n.val + 2)) (ht : T.valid) :
    (⟨⟨n, T⟩, ht⟩ : Pattern) ∈ replayPatternsAt masks hmin := by
  obtain ⟨m, hm, p, hp⟩ := hc T.mask
  have hinv : permuteMask T.mask p.symm = m := by
    rw [← hp, permuteMask_trans, Equiv.self_trans_symm, permuteMask_refl]
  have he : m = T.mask := le_antisymm (hp ▸ hmin m hm p) (hinv ▸ valid_mask_min T ht p.symm)
  have hmem : T.mask ∈ masks := he ▸ hm
  exact List.mem_flatMap.mpr ⟨⟨T.mask, hmem⟩, List.mem_attach _ _, mem_patternsOfMask T ht _ _ _⟩

end EN.Certificate
