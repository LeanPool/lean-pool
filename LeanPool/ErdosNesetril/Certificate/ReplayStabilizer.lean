/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayGraphFingerprint

/-! Restrict the permutation enumeration to vertices of the same colour.
This preserves the order of the original stabilizer list. -/

@[expose] public section

namespace EN.Certificate

section Colour

variable {A : Type*} [DecidableEq A]

/-- Check that a permutation preserves each vertex's mask fingerprint. -/
def preservesColour (colour : A → ℕ) (p : Equiv.Perm A) : Prop := ∀ i, colour (p i) = colour i

instance [Fintype A] (colour : A → ℕ) (p : Equiv.Perm A) : Decidable (preservesColour colour p) :=
  inferInstanceAs (Decidable (∀ i, colour (p i) = colour i))

/-- The swap recursion in `permsOfList`, skipping swaps of different colours. -/
def colourPerms (colour : A → ℕ) : List A → List (Equiv.Perm A)
  | [] => [1]
  | a :: tail =>
    let smaller := colourPerms colour tail
    smaller ++ (tail.filter fun b => colour a == colour b).flatMap fun b =>
      smaller.map fun p => Equiv.swap a b * p

theorem colour_swap {colour : A → ℕ} {a b : A} (h : colour a = colour b) :
    preservesColour colour (Equiv.swap a b) := by
  intro i
  by_cases ha : i = a
  · subst i
    simp [h]
  by_cases hb : i = b
  · subst i
    simp [h]
  · simp [Equiv.swap_apply_of_ne_of_ne ha hb]

theorem preservesColour_mul_swap_iff {colour : A → ℕ} {a b : A} (h : colour a = colour b)
    (p : Equiv.Perm A) :
    preservesColour colour (Equiv.swap a b * p) ↔ preservesColour colour p := by
  have he (i : A) : colour ((Equiv.swap a b * p) i) = colour (p i) := colour_swap h (p i)
  unfold preservesColour
  simp_rw [he]

theorem colourPerms_eq_filter [Fintype A] (colour : A → ℕ) (l : List A) (hl : l.Nodup) :
    colourPerms colour l = (permsOfList l).filter (fun p => decide (preservesColour colour p)) := by
  induction l with
  | nil => simp [colourPerms, permsOfList, preservesColour]
  | cons a tail ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
    simp only [colourPerms, permsOfList, List.filter_append, ih ht, List.filter_flatMap]
    congr 1
    let smaller := (permsOfList tail).filter (fun p => decide (preservesColour colour p))
    have hguard (xs : List A) :
        (xs.filter fun b => colour a == colour b).flatMap (fun b => smaller.map fun p =>
          Equiv.swap a b * p) =
          xs.flatMap (fun b => if colour a = colour b then smaller.map (fun p => Equiv.swap a b
            * p) else []) := by
      induction xs with
      | nil => rfl
      | cons b xs ih =>
        by_cases h : colour a = colour b
        · simp only [List.filter_cons, beq_iff_eq.mpr h, ↓reduceIte, List.flatMap_cons, ih,
          ite_eq_left h]
        · simp only [List.filter_cons, beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte,
            List.flatMap_cons, List.nil_append, ih, ite_eq_right h]
    change (tail.filter fun b => colour a == colour b).flatMap
        (fun b => smaller.map fun p => Equiv.swap a b * p) = _
    rw [hguard]
    apply List.flatMap_congr
    intro b _
    rw [List.filter_map]
    by_cases hab : colour a = colour b
    · simp only [ite_eq_left hab, smaller, Function.comp_def, preservesColour_mul_swap_iff hab]
    · rw [ite_eq_right hab]
      have hn : ((permsOfList tail).filter fun p => decide (preservesColour colour (Equiv.swap a
        b * p))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro p hp he
        have hpa : p a = a := by
          by_contra hne
          exact ha (mem_of_mem_permsOfList hp hne)
        have hf := (of_decide_eq_true he : preservesColour colour (Equiv.swap a b * p)) a
        exact hab (by simpa [Equiv.Perm.mul_apply, hpa] using hf.symm)
      simp [Function.comp_def, hn]

end Colour

/-- Refine the degree of a vertex by the degrees of its neighbours. -/
def maskVertexColour {n : Fin 6} (m : ActiveMask n) (i : Fin (n.val + 2)) : ℕ :=
  maskDegree m i * 8^8 + replayFinSum _ (fun j => if maskAdj m i j then 8 ^ maskDegree m j else 0)

theorem maskVertexColour_fixed {n : Fin 6} (m : ActiveMask n) (p : Equiv.Perm (Fin (n.val + 2)))
    (hp : permuteMask m p = m) : preservesColour (maskVertexColour m) p := by
  have he (i j : Fin (n.val + 2)) : maskAdj m (p i) (p j) = maskAdj m i j := by
    conv_lhs => rw [← hp]
    rw [permuteMask_adj, p.symm_apply_apply, p.symm_apply_apply]
  have hd (i : Fin (n.val + 2)) : maskDegree m (p i) = maskDegree m i := by
    unfold maskDegree
    rw [← replayFinSum_perm p (fun j => (maskAdj m (p i) j).toNat)]
    simp_rw [he]
  intro i
  unfold maskVertexColour
  rw [hd, ← replayFinSum_perm p (fun j => if maskAdj m (p i) j then 8 ^ maskDegree m j else 0)]
  simp_rw [he, hd]

/-- Compute the stabilizer by testing only permutations preserving vertex colour. -/
def fastStabilizer {n : Fin 6} (m : ActiveMask n) : List (Equiv.Perm (Fin (n.val + 2))) :=
  let colours : Array ℕ := Array.ofFn (maskVertexColour m)
  (colourPerms (fun i : Fin (n.val + 2) => colours[i.val]'(by simp [colours]))
    (List.finRange (n.val + 2))).filter (fun p => permuteMaskFast m p == m)

theorem fastStabilizer_eq {n : Fin 6} (m : ActiveMask n) : fastStabilizer m = stabilizer m := by
  unfold fastStabilizer
  simp only [Array.getElem_ofFn, Fin.eta]
  rw [colourPerms_eq_filter _ _ (List.nodup_finRange _), List.filter_filter]
  change (permList n).filter _ = _
  unfold stabilizer
  apply List.filter_congr
  intro p _
  by_cases hp : permuteMaskFast m p = m
  · have hc := maskVertexColour_fixed m p ((permuteMaskFast_eq _ _).symm.trans hp)
    simp [hp, hc]
  · simp [beq_eq_false_iff_ne.mpr hp]

/-- Enumerate the patterns with one verified minimum graph mask. -/
def fastPatternsOfMask {n : Fin 6} (m : ActiveMask n)
    (hmin : ∀ p, m ≤ permuteMask m p) : List Pattern :=
  patternsOfMask m (fastStabilizer m) (fastStabilizer_eq m) hmin

/-- Enumerate patterns on a verified list of minimum graph masks. -/
def fastPatternsAt {n : Fin 6} (masks : List (ActiveMask n))
    (hmin : ∀ m ∈ masks, ∀ p, m ≤ permuteMask m p) : List Pattern :=
  masks.attach.flatMap (fun m => fastPatternsOfMask m.val (hmin m.val m.property))

theorem mem_fastPatternsAt {n : Fin 6} (masks : List (ActiveMask n))
    (hmin : ∀ m ∈ masks, ∀ p, m ≤ permuteMask m p) (hc : MaskCover masks)
    (T : LabelledPattern (n.val + 2)) (ht : T.valid) :
    (⟨⟨n, T⟩, ht⟩ : Pattern) ∈ fastPatternsAt masks hmin := by
  have hmem : T.mask ∈ masks := by
    obtain ⟨m, hm, p, hp⟩ := hc T.mask
    have hinv : permuteMask T.mask p.symm = m := by
      rw [← hp, permuteMask_trans, Equiv.self_trans_symm, permuteMask_refl]
    have he : m = T.mask := le_antisymm (hp ▸ hmin m hm p) (hinv ▸ valid_mask_min T ht p.symm)
    exact he ▸ hm
  exact List.mem_flatMap.mpr ⟨⟨T.mask, hmem⟩, List.mem_attach _ _, mem_patternsOfMask T ht _ _ _⟩

end EN.Certificate
