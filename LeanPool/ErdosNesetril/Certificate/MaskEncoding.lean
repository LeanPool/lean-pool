/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.MaskOrbits
public import LeanPool.ErdosNesetril.Certificate.PatternEncoding

/-! The bit-permutation implementation used by the table generator agrees
with relabelling the active adjacency relation. -/

@[expose] public section

namespace EN.Certificate

local notation "pairIndex" => LabelledPattern.pairIndex

private theorem pairNumber_eq {a : Nat} (x y : Fin a) :
    pairNumber a x.val y.val = pairIndex x y := rfl

private theorem remap_fold (images : Array Nat) (mask : Nat) (is : List Nat) (initial bit : Nat) :
    ((is.foldl (fun out i => if mask.testBit i then out ||| (1 <<< images[i]!) else out)
      initial).testBit bit = true) ↔
      initial.testBit bit = true ∨ ∃ i ∈ is, mask.testBit i = true ∧ images[i]! = bit := by
  induction is generalizing initial with
  | nil => simp
  | cons i tail ih =>
    by_cases h : mask.testBit i = true
    · simp only [List.foldl_cons, h, ite_true, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons,
        or_and_right, exists_or]
      have hsig : (1 <<< images[i]!).testBit bit = true ↔ images[i]! = bit := by
        rw [Nat.shiftLeft_eq, one_mul]
        simp [Nat.testBit_two_pow, eq_comm]
      rw [hsig]
      simp [h, or_assoc]
    · simp [List.foldl_cons, h, ih, or_and_right, exists_or]

private theorem remap_bit (images : Array Nat) (mask bit : Nat) :
    (remapMask images mask).testBit bit = true ↔
      ∃ i < images.size, mask.testBit i = true ∧ images[i]! = bit := by
  unfold remapMask
  rw [remap_fold]
  simp

private theorem image_size {n : Fin 6} (σ : Equiv.Perm (Fin (n.val + 2))) :
    (Relabelling.ofPerm (pairs (n.val + 2)) σ).pairImages.size = (n.val + 2).choose 2 := by
  simp [Relabelling.ofPerm, (pairs_spec n).1]

private theorem image_pair {n : Fin 6} (σ : Equiv.Perm (Fin (n.val + 2)))
    (x y : Fin (n.val + 2)) (h : x < y) :
    (Relabelling.ofPerm (pairs (n.val + 2)) σ).pairImages[pairIndex x y]! = pairIndex (σ x) (σ
      y) := by
  have hp : pairIndex x y < (pairs (n.val + 2)).size :=
    (Array.getElem?_eq_some_iff.mp ((pairs_spec n).2 x y h)).1
  have he : (pairs (n.val + 2))[pairIndex x y]'hp = (x.val, y.val) := by
    exact (Array.getElem?_eq_some_iff.mp ((pairs_spec n).2 x y h)).2
  simp [Relabelling.ofPerm, getElem!_pos, hp, he, pairNumber_eq, x.isLt, y.isLt]

private theorem remap_bound {n : Fin 6} (m : ActiveMask n) (σ : Equiv.Perm (Fin (n.val + 2)))
    (b : Nat) (h : (remapMask (Relabelling.ofPerm (pairs (n.val + 2)) σ).pairImages
      m.val).testBit b = true) :
    b < (n.val + 2).choose 2 := by
  obtain ⟨i, hi, _, hbi⟩ := (remap_bit ..).mp h
  rw [image_size] at hi
  obtain ⟨x, y, hxy, hix, _⟩ := pair_index_of_lookup n ⟨i, hi⟩
  change pairIndex x y = i at hix
  rw [← hix, image_pair σ x y hxy] at hbi
  rcases lt_or_gt_of_ne (σ.injective.ne hxy.ne) with h | h
  · exact hbi ▸ (Stability.pairIndex_spec_small n).1 ⟨(σ x, σ y), h⟩
  · rw [pairIndex_comm] at hbi
    exact hbi ▸ (Stability.pairIndex_spec_small n).1 ⟨(σ y, σ x), h⟩

private theorem maskAdj_testBit {n : Fin 6} (m : ActiveMask n) (x y : Fin (n.val + 2)) (h : x ≠ y) :
    maskAdj m x y = m.val.testBit (pairIndex x y) := by
  have hne := bne_iff_ne.mpr h
  simp [maskAdj, LabelledPattern.adjacent, hne]

/-- Numerical remapping is the same operation as permuting the typed mask. -/
theorem remapMask_eq {n : Fin 6} (m : ActiveMask n) (σ : Equiv.Perm (Fin (n.val + 2))) :
    remapMask (Relabelling.ofPerm (pairs (n.val + 2)) σ).pairImages m.val =
      (permuteMask m σ).val := by
  apply Nat.eq_of_testBit_eq
  intro b
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hbit
    obtain ⟨i, hi, hmi, hib⟩ := (remap_bit ..).mp hbit
    rw [image_size] at hi
    obtain ⟨x, y, hxy, hix, _⟩ := pair_index_of_lookup n ⟨i, hi⟩
    change pairIndex x y = i at hix
    rw [← hix, image_pair σ x y hxy] at hib
    rw [← hib, ← maskAdj_testBit _ _ _ (σ.injective.ne hxy.ne), permuteMask_adj]
    simpa [maskAdj_testBit, hxy.ne, hix] using hmi
  · intro hb
    have hlt : b < (n.val + 2).choose 2 := by
      by_contra! hlarge
      have hb' := Nat.testBit_lt_two_pow ((permuteMask m σ).isLt.trans_le
        (Nat.pow_le_pow_right (by decide) hlarge))
      rw [hb'] at hb
      contradiction
    obtain ⟨u, v, huv, he, _⟩ := pair_index_of_lookup n ⟨b, hlt⟩
    change pairIndex u v = b at he
    have hneq : σ.symm u ≠ σ.symm v := σ.symm.injective.ne huv.ne
    have hs : maskAdj m (σ.symm u) (σ.symm v) = true := by
      rw [← permuteMask_adj, maskAdj_testBit _ _ _ huv.ne, he]
      exact hb
    apply (remap_bit ..).mpr
    rw [image_size]
    rcases lt_or_gt_of_ne hneq with ho | ho
    · refine ⟨pairIndex (σ.symm u) (σ.symm v),
        (Stability.pairIndex_spec_small n).1 ⟨(σ.symm u, σ.symm v), ho⟩, ?_, ?_⟩
      · rwa [maskAdj_testBit _ _ _ hneq] at hs
      · rw [image_pair σ _ _ ho, σ.apply_symm_apply, σ.apply_symm_apply]
        exact he
    · refine ⟨pairIndex (σ.symm v) (σ.symm u),
        (Stability.pairIndex_spec_small n).1 ⟨(σ.symm v, σ.symm u), ho⟩, ?_, ?_⟩
      · rw [pairIndex_comm]
        rwa [maskAdj_testBit _ _ _ hneq] at hs
      · rw [image_pair σ _ _ ho, σ.apply_symm_apply, σ.apply_symm_apply, pairIndex_comm]
        exact he

end EN.Certificate
