/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves

/-! On the complete seven-vertex graph the minimum pair of marks is determined
by whether the edges coincide, meet at one vertex, or are disjoint. The
lower bounds use only the marked endpoints. Three explicit permutations
suffice to exclude all other ordered pairs. -/

@[expose] public section

namespace EN.Certificate

/-- The adjacency mask of the complete graph on seven active vertices. -/
def completeSeven : ActiveMask 5 := 2097151

private def intersectionKind (a b c d : Fin 7) : ℕ :=
  if (a = c ∧ b = d) ∨ (a = d ∧ b = c) then 0
  else if a = c ∨ a = d ∨ b = c ∨ b = d then 1 else 2

private theorem intersectionKind_perm (p : Equiv.Perm (Fin 7)) (a b c d : Fin 7) :
    intersectionKind (p a) (p b) (p c) (p d) = intersectionKind a b c d := by
  simp only [intersectionKind, p.injective.eq_iff]

private def secondIndex (kind : ℕ) : ℕ :=
  if kind = 0 then 0 else if kind = 1 then 1 else 11

private theorem completePair_lower :
    ∀ a b c d : Fin 7, a ≠ b → c ≠ d →
      let i := LabelledPattern.pairIndex a b
      let j := LabelledPattern.pairIndex c d
      0 < min i j ∨
        0 = min i j ∧ secondIndex (intersectionKind a b c d) ≤ max i j := by
  decide +kernel

private theorem completeSeven_adj :
    ∀ x y : Fin 7, maskAdj completeSeven x y = decide (x ≠ y) := by
  decide +kernel

private theorem completeSeven_perm (p : Equiv.Perm (Fin 7)) :
    permuteMask completeSeven p = completeSeven := by
  apply mask_eq_of_adj_eq (S := dummy (permuteMask completeSeven p)) (T := dummy completeSeven)
  funext i j
  change maskAdj (permuteMask completeSeven p) i j = maskAdj completeSeven i j
  simp only [permuteMask_adj, completeSeven_adj, p.symm.injective.ne_iff]

/-- The smaller family of permutations sufficient for the complete-mask target check. -/
def completeSevenShortPerms : List (Equiv.Perm (Fin 7)) :=
  [(Equiv.swap 2 3 * Equiv.swap 2 4 * Equiv.swap 2 5 * Equiv.swap 2 6),
   (Equiv.swap 0 2 * Equiv.swap 0 1),
   (Equiv.swap 0 1 * Equiv.swap 3 4 * Equiv.swap 3 5 * Equiv.swap 3 6)]

private def completeMarkTest (a b : Mark completeSeven) (s : CompactAction) : Bool :=
  let (c, d) := zeroMarkPair a b s
  let i := LabelledPattern.pairIndex a.val.1 a.val.2
  let j := LabelledPattern.pairIndex b.val.1 b.val.2
  decide (i < c ∨ i = c ∧ j ≤ d)

private theorem completeShort_sound (p q : Mark completeSeven) :
    LabelledPattern.pairIndex p.val.1 p.val.2 ≤ LabelledPattern.pairIndex q.val.1 q.val.2 →
    (completeSevenShortPerms.map compactAction).all (completeMarkTest p q) = true →
    LabelledPattern.pairIndex p.val.1 p.val.2 = 0 ∧
      LabelledPattern.pairIndex q.val.1 q.val.2 =
        secondIndex (intersectionKind p.val.1 p.val.2 q.val.1 q.val.2) := by
  revert p q
  decide +kernel

private theorem completeMarkTest_of_short (p q : Mark completeSeven)
    (h : LabelledPattern.pairIndex p.val.1 p.val.2 ≤ LabelledPattern.pairIndex q.val.1 q.val.2)
    (σ : Equiv.Perm (Fin 7))
    (hs : (completeSevenShortPerms.map compactAction).all (completeMarkTest p q) = true) :
    completeMarkTest p q (compactAction σ) = true := by
  obtain ⟨ha, hb⟩ := completeShort_sound p q h hs
  have hread (v : Fin 7) : (compactAction σ).images[v.val]! = (σ v).val := by
    unfold compactAction
    rw [getElem!_pos _ _ (by simpa only [Array.size_ofFn] using v.isLt), Array.getElem_ofFn]
  have number_eq (x y : Fin 7) :
      pairNumber ((5 : Fin 6).val + 2) x.val y.val = LabelledPattern.pairIndex x y := rfl
  simp only [completeMarkTest, zeroMarkPair, hread, number_eq, decide_eq_true_eq, ha, hb]
  simpa only [intersectionKind_perm] using
    completePair_lower (σ p.val.1) (σ p.val.2) (σ q.val.1) (σ q.val.2)
      (σ.injective.ne p.property.1.ne) (σ.injective.ne q.property.1.ne)

private theorem completeMarkTest_all (p q : Mark completeSeven)
    (h : LabelledPattern.pairIndex p.val.1 p.val.2 ≤ LabelledPattern.pairIndex q.val.1 q.val.2) :
    (compactStabilizer completeSeven).all (completeMarkTest p q) =
      (completeSevenShortPerms.map compactAction).all (completeMarkTest p q) := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro hf
    apply List.all_eq_true.mpr
    intro a ha
    obtain ⟨p', _, rfl⟩ := List.mem_map.mp ha
    apply List.all_eq_true.mp hf
    apply List.mem_map.mpr
    exact ⟨p', by rw [fastStabilizer_eq, mem_stabilizer]; exact completeSeven_perm p', rfl⟩
  · intro hf
    apply List.all_eq_true.mpr
    intro a ha
    obtain ⟨p', _, rfl⟩ := List.mem_map.mp ha
    exact completeMarkTest_of_short p q h p' hf

theorem completeSeven_compactKeys :
    compactKeysOfMask completeSeven (compactStabilizer completeSeven) =
      compactZeroKeysOfMask completeSeven (completeSevenShortPerms.map compactAction) := by
  rw [compactKeysOfMask_seven_eq]
  unfold compactZeroKeysOfMask
  split
  · apply List.flatMap_congr
    intro p _
    apply List.filterMap_congr rfl
    intro q _
    let a := LabelledPattern.pairIndex p.val.1 p.val.2
    let b := LabelledPattern.pairIndex q.val.1 q.val.2
    change (if a ≤ b ∧ (compactStabilizer completeSeven).all (completeMarkTest p q) = true
      then _ else _) =
      (if a ≤ b ∧ (completeSevenShortPerms.map compactAction).all (completeMarkTest p q) = true
      then _ else _)
    by_cases hab : a ≤ b
    · rw [completeMarkTest_all p q hab]
    · simp [hab]
  · rfl

theorem completeSeven_count :
    (compactKeysOfMask completeSeven (compactStabilizer completeSeven)).length = 3 := by
  rw [completeSeven_compactKeys]
  decide +kernel

end EN.Certificate
