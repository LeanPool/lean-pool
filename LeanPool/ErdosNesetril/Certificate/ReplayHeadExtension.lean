/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayGraphFingerprint

/-! Numerical minimum graph masks can be verified using the candidates
obtained by adjoining the first vertex to a smaller minimum mask. -/

@[expose] public section

namespace EN.Certificate

theorem headMaskWidth (n : Fin 6) (h : n.val + 1 < 6) :
    (n.val + 2).choose 2 + (n.val + 2) = ((Next n h).val + 2).choose 2 := by
  change (n.val + 2).choose 2 + (n.val + 2) = (n.val + 3).choose 2
  clear h
  revert n
  decide

theorem tailPairIndex (n : Fin 6) (i j : Fin (n.val + 2)) :
    LabelledPattern.pairIndex i.succ j.succ = LabelledPattern.pairIndex i j + (n.val + 2) := by
  revert n i j
  decide

/-- Delete position zero, whose incident pairs form the low bits. -/
def maskTail {n : Fin 6} (h : n.val + 1 < 6) (m : ActiveMask (Next n h)) : ActiveMask n :=
  ⟨m.val / 2 ^ (n.val + 2), by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    rw [← Nat.pow_add, headMaskWidth n h]
    exact m.isLt⟩

theorem maskTail_adj {n : Fin 6} (h : n.val + 1 < 6) (m : ActiveMask (Next n h))
    (i j : Fin (n.val + 2)) : maskAdj (maskTail h m) i j = maskAdj m i.succ j.succ := by
  change ((i != j) && (m.val / 2 ^ (n.val + 2)).testBit (LabelledPattern.pairIndex i j)) =
    ((i.succ != j.succ) && m.val.testBit (LabelledPattern.pairIndex i.succ j.succ))
  rw [Nat.testBit_div_two_pow, tailPairIndex]
  by_cases hij : i = j
  · simp [hij]
  · have hs : i.succ ≠ j.succ := fun he => hij (Fin.succ_injective _ he)
    simp [bne_iff_ne.mpr hij, bne_iff_ne.mpr hs]

/-- Extend a permutation of the tail by fixing the first position. -/
def extendTailPerm {n : Fin 6} (h : n.val + 1 < 6)
    (p : Equiv.Perm (Fin (n.val + 2))) : Equiv.Perm (Fin ((Next n h).val + 2)) :=
  (finSuccEquiv (n.val + 2)).trans
    ((Equiv.optionCongr p).trans (finSuccEquiv (n.val + 2)).symm)

theorem extendTailPerm_succ {n : Fin 6} (h : n.val + 1 < 6)
    (p : Equiv.Perm (Fin (n.val + 2))) (i : Fin (n.val + 2)) :
    extendTailPerm h p i.succ = (p i).succ := by
  simp [extendTailPerm]

theorem extendTailPerm_symm {n : Fin 6} (h : n.val + 1 < 6)
    (p : Equiv.Perm (Fin (n.val + 2))) : (extendTailPerm h p).symm = extendTailPerm h p.symm := by
  rfl

theorem maskTail_permute {n : Fin 6} (h : n.val + 1 < 6) (m : ActiveMask (Next n h))
    (p : Equiv.Perm (Fin (n.val + 2))) :
    maskTail h (permuteMask m (extendTailPerm h p)) = permuteMask (maskTail h m) p := by
  apply mask_eq_of_adj_eq (S := dummy (maskTail h (permuteMask m (extendTailPerm h p))))
    (T := dummy (permuteMask (maskTail h m) p))
  funext i j
  change maskAdj (maskTail h (permuteMask m (extendTailPerm h p))) i j =
    maskAdj (permuteMask (maskTail h m) p) i j
  rw [maskTail_adj, permuteMask_adj, permuteMask_adj, extendTailPerm_symm, extendTailPerm_succ,
    extendTailPerm_succ, maskTail_adj]

theorem maskTail_min {n : Fin 6} (h : n.val + 1 < 6) (m : ActiveMask (Next n h))
    (hm : ∀ p, m ≤ permuteMask m p) (p : Equiv.Perm (Fin (n.val + 2))) :
    maskTail h m ≤ permuteMask (maskTail h m) p := by
  rw [← maskTail_permute]
  exact Nat.div_le_div_right (hm (extendTailPerm h p))

/-- The low bits describe the edges incident with the new first vertex. -/
def headExtension {n : Fin 6} (h : n.val + 1 < 6) (m : ActiveMask n)
    (low : Fin (2 ^ (n.val + 2))) : ActiveMask (Next n h) :=
  ⟨low.val + m.val * 2 ^ (n.val + 2), by
    have hm := m.isLt
    have hl := low.isLt
    calc
      _ < 2 ^ (n.val + 2) + m.val * 2 ^ (n.val + 2) := Nat.add_lt_add_right hl _
      _ = (m.val + 1) * 2 ^ (n.val + 2) := by rw [Nat.add_mul, one_mul, Nat.add_comm]
      _ ≤ (2 ^ ((n.val + 2).choose 2)) * 2 ^ (n.val + 2) := Nat.mul_le_mul_right _ hm
      _ = _ := by rw [← Nat.pow_add, headMaskWidth n h]⟩

/-- Enumerate active masks obtained by attaching a new first position. -/
def headExtensions {n : Fin 6} (h : n.val + 1 < 6) (old : List (ActiveMask n)) :
    List (ActiveMask (Next n h)) :=
  old.flatMap fun m => (List.finRange (2 ^ (n.val + 2))).map (headExtension h m)

theorem maskTail_headExtension {n : Fin 6} (h : n.val + 1 < 6) (m : ActiveMask n)
    (low : Fin (2 ^ (n.val + 2))) : maskTail h (headExtension h m low) = m := by
  apply Fin.ext
  change (low.val + m.val * 2 ^ (n.val + 2)) / 2 ^ (n.val + 2) = m.val
  rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt low.isLt, zero_add]

theorem headExtension_firstAdj {n : Fin 6} (h : n.val + 1 < 6) (m : ActiveMask n)
    (low : Fin (2 ^ (n.val + 2))) (i : Fin (n.val + 2)) :
    maskAdj (headExtension h m low) 0 i.succ = low.val.testBit i.val := by
  have hidx : LabelledPattern.pairIndex (0 : Fin ((Next n h).val + 2)) i.succ = i.val := by
    simp [LabelledPattern.pairIndex]
  have hmod : (headExtension h m low).val % 2 ^ (n.val + 2) = low.val := by
    change (low.val + m.val * 2 ^ (n.val + 2)) % 2 ^ (n.val + 2) = low.val
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt low.isLt]
  change (((0 : Fin ((Next n h).val + 2)) != i.succ) &&
      (headExtension h m low).val.testBit (LabelledPattern.pairIndex 0 i.succ)) = _
  simp only [bne_iff_ne.mpr (Fin.succ_ne_zero i).symm, Bool.true_and, hidx]
  have hb := congrArg (fun x : Nat => x.testBit i.val) hmod
  simpa only [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and] using hb

/-- Move the last position to the front and shift the other positions. -/
def moveLastToHead {n : Fin 6} (h : n.val + 1 < 6) : Equiv.Perm (Fin ((Next n h).val + 2)) :=
  (finSuccEquivLast (n := n.val + 2)).trans (finSuccEquiv (n.val + 2)).symm

private theorem extensionMask_adj_replay {n : Fin 6} (h : n.val + 1 < 6) (m : ActiveMask n)
    (s : Fin (n.val + 2) → Bool) (i j : Fin (n.val + 2) ⊕ Fin 1) :
    maskAdj (extensionMask h m s)
      (finSumFinEquiv (m := n.val + 2) (n := 1) i)
      (finSumFinEquiv (m := n.val + 2) (n := 1) j) = extensionAdj m s i j := by
  rw [extensionMask, encodeMaskFast_eq]
  let e : Fin (n.val + 2) ⊕ Fin 1 ≃ Fin ((Next n h).val + 2) := finSumFinEquiv
  have hs (a b : Fin (n.val + 2) ⊕ Fin 1) : extensionAdj m s a b = extensionAdj m s b a := by
    cases a <;> cases b <;> first | rfl | exact maskAdj_comm _ _ _
  have hl (a : Fin (n.val + 2) ⊕ Fin 1) : extensionAdj m s a a = false := by
    cases a <;> simp [extensionAdj, maskAdj, LabelledPattern.adjacent]
  have he := Stability.encodeMask_correct (n := Next n h)
    (fun i j => extensionAdj m s (e.symm i) (e.symm j))
    (fun _ _ => hs _ _) (fun _ => hl _) (e i) (e j)
  simpa only [Equiv.symm_apply_apply, e, maskAdj, LabelledPattern.adjacent] using he

theorem headExtension_eq_move {n : Fin 6} (h : n.val + 1 < 6) (m : ActiveMask n)
    (low : Fin (2 ^ (n.val + 2))) :
    headExtension h m low = permuteMask (extensionMask h m (signatureFromBits low))
      (moveLastToHead h) := by
  let c := extensionMask h m (signatureFromBits low)
  have htail (i j : Fin (n.val + 2)) : maskAdj c i.castSucc j.castSucc = maskAdj m i j :=
    extensionMask_adj_replay h m _ (Sum.inl i) (Sum.inl j)
  have hlast (i : Fin (n.val + 2)) : maskAdj c i.castSucc (Fin.last _) = low.val.testBit i.val :=
    extensionMask_adj_replay h m _ (Sum.inl i) (Sum.inr (0 : Fin 1))
  apply mask_eq_of_adj_eq (S := dummy (headExtension h m low)) (T := dummy (permuteMask c
    (moveLastToHead h)))
  funext i j
  change maskAdj (headExtension h m low) i j = maskAdj (permuteMask c (moveLastToHead h)) i j
  rw [permuteMask_adj]
  have hz : (moveLastToHead h (n := n)).symm 0 = Fin.last _ := by simp [moveLastToHead]
  have hs (i : Fin (n.val + 2)) : (moveLastToHead h (n := n)).symm i.succ = i.castSucc := by
    simp [moveLastToHead]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · rw [hz]
    simp [maskAdj, LabelledPattern.adjacent]
  · rw [hz, hs, headExtension_firstAdj, maskAdj_comm c, hlast]
  · rw [hs, hz, maskAdj_comm (headExtension h m low), headExtension_firstAdj, hlast]
  · rw [hs, hs, ← maskTail_adj, maskTail_headExtension, htail]

theorem headExtensions_eq_move {n : Fin 6} (h : n.val + 1 < 6) (old : List (ActiveMask n)) :
    headExtensions h old = (extensionMasks h old).map (fun c => permuteMask c (moveLastToHead
      h)) := by
  simp only [headExtensions, extensionMasks, signatureList, List.map_flatMap, List.map_map,
    Function.comp_def]
  apply List.flatMap_congr
  intro m _
  exact List.map_congr_left fun low _ => headExtension_eq_move h m low

theorem headExtensions_mem {n : Fin 6} (h : n.val + 1 < 6) (old : List (ActiveMask n))
    (m : ActiveMask (Next n h)) (hm : maskTail h m ∈ old) : m ∈ headExtensions h old := by
  let low : Fin (2 ^ (n.val + 2)) := ⟨m.val % 2 ^ (n.val + 2), Nat.mod_lt _ (by positivity)⟩
  refine List.mem_flatMap.mpr ⟨maskTail h m, hm, List.mem_map.mpr ⟨low, List.mem_finRange _, ?_⟩⟩
  apply Fin.ext
  change m.val % 2 ^ (n.val + 2) + m.val / 2 ^ (n.val + 2) * 2 ^ (n.val + 2) = _
  rw [Nat.mul_comm, Nat.mod_add_div]

theorem minMask_mem {n : Fin 6} (reps : List (ActiveMask n)) (hc : MaskCover reps)
    (hmin : ∀ m ∈ reps, ∀ p, m ≤ permuteMask m p) (m : ActiveMask n)
    (hm : ∀ p, m ≤ permuteMask m p) : m ∈ reps := by
  obtain ⟨r, hr, p, hp⟩ := hc m
  have hi : permuteMask m p.symm = r := by
    rw [← hp, permuteMask_trans, Equiv.self_trans_symm, permuteMask_refl]
  have he : r = m := le_antisymm (hp ▸ hmin r hr p) (hi ▸ hm p.symm)
  exact he ▸ hr

theorem mask_has_minimum {n : Fin 6} (m : ActiveMask n) :
    ∃ q, ∀ p, permuteMask m q ≤ permuteMask m p := by
  refine ⟨canonicalPerm (dummy m), fun p => ?_⟩
  have hp := canonicalPerm_min (dummy m) p
  rw [key_cons (dummy m) (canonicalPerm (dummy m)), key_cons (dummy m) p] at hp
  change (permuteMask m (canonicalPerm (dummy m))).val ≤ (permuteMask m p).val
  rcases lt_or_eq_of_le hp with hlt | heq
  · exact List.head_le_of_lt hlt
  · exact (congrArg (List.headD · 0) heq).le

/-- Inductive verification of the minimum labellings. Graph coverage and
fingerprint distinctness are verified separately. -/
theorem headExtensions_verify_min {n : Fin 6} (h : n.val + 1 < 6) (old : List (ActiveMask n))
    (reps : List (ActiveMask (Next n h))) (oldCover : MaskCover old)
    (oldMin : ∀ m ∈ old, ∀ p, m ≤ permuteMask m p)
    (hinj : Set.InjOn maskFingerprint {m | m ∈ reps})
    (headBound : ∀ c ∈ headExtensions h old,
      ∃ r ∈ reps, maskFingerprint r = maskFingerprint c ∧ r ≤ c) :
    ∀ r ∈ reps, ∀ p, r ≤ permuteMask r p := by
  intro r hr p
  obtain ⟨q, hq⟩ := mask_has_minimum r
  let c := permuteMask r q
  have hcMin (σ) : c ≤ permuteMask c σ := by
    exact permuteMask_trans r q σ ▸ hq (q.trans σ)
  have ht := minMask_mem old oldCover oldMin (maskTail h c) (maskTail_min h c hcMin)
  obtain ⟨s, hs, hf, hb⟩ := headBound c (headExtensions_mem h old c ht)
  have he : s = r := hinj hs hr (hf.trans (maskFingerprint_perm r q))
  exact (he ▸ hb).trans (hq p)

/-- Check the lower bound on head extensions using the same representatives
as in the already checked last-extension witnesses. -/
def maskHeadBoundOK {n : Fin 6} (h : n.val + 1 < 6) (reps : Array (ActiveMask (Next n h)))
    (cs : List (ActiveMask (Next n h))) (ws : List MaskWitness) : Bool :=
  (cs.zip ws).all fun (c, w) =>
    reps[w.representative]?.any fun r => decide (r ≤ permuteMaskFast c (moveLastToHead h))

private theorem maskHeadBound_entry {n : Fin 6} (h : n.val + 1 < 6)
    (reps : Array (ActiveMask (Next n h))) (cs : List (ActiveMask (Next n h))) (ws : List
      MaskWitness)
    (hc : maskCatalogueOK reps cs ws = true) (hb : maskHeadBoundOK h reps cs ws = true)
    (c : ActiveMask (Next n h)) (hmem : c ∈ cs) :
    ∃ r ∈ reps.toList,
      maskFingerprint r = maskFingerprint (permuteMask c (moveLastToHead h)) ∧
        r ≤ permuteMask c (moveLastToHead h) := by
  obtain ⟨hlen, hall⟩ := Bool.and_eq_true_iff.mp hc
  have he : cs.length = ws.length := eq_of_beq hlen
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hj : i < (cs.zip ws).length := by simpa [List.length_zip, ← he] using hi
  have hm := List.getElem_mem (l := cs.zip ws) hj
  have hv := List.all_eq_true.mp hall _ hm
  have hl := List.all_eq_true.mp hb _ hm
  simp only [List.getElem_zip, checkMaskWitness] at hv
  simp only [List.getElem_zip] at hl
  cases hr : reps[ws[i].representative]? with
  | none => simp [hr] at hv
  | some r =>
    have hmRep : r ∈ reps.toList := by
      obtain ⟨_, he⟩ := Array.getElem?_eq_some_iff.mp hr
      rw [← he]
      simp
    obtain ⟨p, hp⟩ := maskWitnessOK_exists cs[i] r ws[i].relabelling (by simpa [hr] using hv)
    refine ⟨r, hmRep, ?_, ?_⟩
    · rw [maskFingerprint_perm, ← hp, maskFingerprint_perm]
    · simpa [hr, permuteMaskFast_eq] using hl

theorem maskHeadBoundChunks_sound {n : Fin 6} (h : n.val + 1 < 6)
    (reps : Array (ActiveMask (Next n h))) (candidates : List (List (ActiveMask (Next n h))))
    (witnesses : List (List MaskWitness))
    (hc : List.Forall₂ (fun cs ws => maskCatalogueOK reps cs ws = true) candidates witnesses)
    (hb : List.Forall₂ (fun cs ws => maskHeadBoundOK h reps cs ws = true) candidates witnesses)
    (c : ActiveMask (Next n h)) (hmem : c ∈ candidates.flatten) :
    ∃ r ∈ reps.toList,
      maskFingerprint r = maskFingerprint (permuteMask c (moveLastToHead h)) ∧
        r ≤ permuteMask c (moveLastToHead h) := by
  induction hc with
  | nil => simp at hmem
  | @cons cs ws css wss hentry _ ih =>
    cases hb with
    | cons hbound hrest =>
      rcases List.mem_append.mp hmem with hhere | hlater
      · exact maskHeadBound_entry h reps cs ws hentry hbound c hhere
      · exact ih hrest hlater

theorem minimumMasks_of_headWitnesses {n : Fin 6} (h : n.val + 1 < 6)
    (old : List (ActiveMask n)) (reps : Array (ActiveMask (Next n h)))
    (candidates : List (List (ActiveMask (Next n h)))) (witnesses : List (List MaskWitness))
    (hparts : candidates.flatten = extensionMasks h old)
    (oldCover : MaskCover old) (oldMin : ∀ m ∈ old, ∀ p, m ≤ permuteMask m p)
    (hinj : Set.InjOn maskFingerprint {m | m ∈ reps.toList})
    (hc : List.Forall₂ (fun cs ws => maskCatalogueOK reps cs ws = true) candidates witnesses)
    (hb : List.Forall₂ (fun cs ws => maskHeadBoundOK h reps cs ws = true) candidates witnesses) :
    ∀ r ∈ reps.toList, ∀ p, r ≤ permuteMask r p := by
  apply headExtensions_verify_min h old reps.toList oldCover oldMin hinj
  intro c hmem
  rw [headExtensions_eq_move, ← hparts] at hmem
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hmem
  exact maskHeadBoundChunks_sound h reps candidates witnesses hc hb d hd

end EN.Certificate

namespace EN.Certificate

/-- Check the numeric lower bound in head order directly. -/
def lowerHeads {n : Fin 6} (lookup : ℕ → Option (ActiveMask n)) (cs : List (ActiveMask n))
    (ws : List MaskWitness) : Bool :=
  (cs.zip ws).all fun (c, w) =>
    (lookup w.representative).any fun r => decide (r ≤ c)

theorem headBound_direct {n : Fin 6} (h : n.val + 1 < 6)
    (reps : Array (ActiveMask (Next n h))) (old : List (ActiveMask n)) (ws : List MaskWitness)
    (lookup : ℕ → Option (ActiveMask (Next n h))) (he : ∀ i, lookup i = reps[i]?) :
    maskHeadBoundOK h reps (extensionMasks h old) ws =
    lowerHeads lookup (headExtensions h old) ws := by
  rw [headExtensions_eq_move]
  simp only [lowerHeads, maskHeadBoundOK, List.zip_map_left, List.all_map,
    Function.comp_def, permuteMaskFast_eq, he]
  rfl

end EN.Certificate
