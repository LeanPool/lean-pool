/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
-- Modified for Lean Pool integration.
module

public import LeanPool.MacMahon.Partitions

/-!
# Corner incidence and usable varieties
-/

@[expose] public section
namespace MacMahon
theorem cornerAt_mem : ∀ i j : Label, i ≠ j → ∀ k : Slot,
    HasCorner (i, j) (cornerAt i j k) := by decide +kernel

theorem every_corner : ∀ c : Corner, ∃ i j : Label, i ≠ j ∧
    ∃ k : Slot, cornerAt i j k = c := by decide +kernel

/-- A shared corner can be found by searching the target's incident corners. -/
private theorem usable_iff_any (target candidate : Pair) :
    Usable target candidate ↔
      (cornerList target.1 target.2).any (cornerList candidate.1 candidate.2).contains = true := by
  rw [List.any_eq_true]
  exact exists_congr fun _ => and_congr_right fun _ => List.contains_iff_mem.symm

private theorem usable_corner_check : ∀ i j : Label, i ≠ j → ∀ p : Pair,
    (cornerList i j).any (cornerList p.1 p.2).contains = true ↔ p.1 ≠ p.2 ∧
      (p = (i, j) ∨ (p.1 ≠ i ∧ p.2 ≠ j ∧ p ≠ (j, i))) := by
  decide +kernel

theorem usable_rule : ∀ i j : Label, i ≠ j → ∀ p : Pair,
    Usable (i, j) p ↔ p.1 ≠ p.2 ∧
      (p = (i, j) ∨ (p.1 ≠ i ∧ p.2 ≠ j ∧ p ≠ (j, i))) := by
  as_aux_lemma =>
    exact fun i j hij p => (usable_iff_any (i, j) p).trans (usable_corner_check i j hij p)

theorem partition_corner_support : ∀ b : Fin 10, ∀ p : Pair,
    HasCorner p (partitionCorner b) → winner b p = 1 := by decide +kernel

end MacMahon
