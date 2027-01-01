/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.CanonicalKey

/-! Partition weighted maps by the induced adjacency on their labelled
positions. Since the maps may identify nonadjacent positions, the same
identity also accounts for repeated host vertices. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

/-- The active masks at a size from two through seven. -/
abbrev ActiveMask (n : Fin 6) :=
  Fin (2 ^ ((n.val + 2).choose 2))

/-- The adjacency relation stored in an active bit mask. The dummy marks and
leaves are unused in this projection. -/
def maskAdj {n : Fin 6} (mask : ActiveMask n) : Fin (n.val + 2) → Fin (n.val + 2) → Bool :=
  (⟨mask, (0, 0), (0, 0), fun _ => 0⟩ : LabelledPattern (n.val + 2)).adjacent

theorem maskAdj_comm {n : Fin 6} (mask : ActiveMask n) (i j : Fin (n.val + 2)) :
    maskAdj mask i j = maskAdj mask j i :=
  adjacent_comm (⟨mask, (0, 0), (0, 0), fun _ => 0⟩ : LabelledPattern (n.val + 2)) i j

variable {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]

/-- The adjacency signature of an arbitrary assignment of active positions. -/
def mapMask {n : Fin 6} (π : Fin (n.val + 2) → V) : ActiveMask n :=
  Stability.encodeMask (fun i j => decide (H.Adj (π i) (π j)))

theorem maskAdj_mapMask {n : Fin 6} (π : Fin (n.val + 2) → V) (i j : Fin (n.val + 2)) :
    maskAdj (mapMask H π) i j = decide (H.Adj (π i) (π j)) :=
  Stability.encodeMask_correct _ (fun k l => by simp [H.adj_comm (u := π k) (v := π l)])
    (fun k => by simp) i j

/-- Each map is faithful for precisely its own active mask. -/
theorem respectsAdjacency_mask_iff {n : Fin 6} (mask : ActiveMask n) (π : Fin (n.val + 2) → V) :
    RespectsAdjacency H (maskAdj mask) π ↔ mapMask H π = mask := by
  constructor
  · intro h
    let p : LabelledPattern (n.val + 2) := ⟨mapMask H π, (0, 0), (0, 0), fun _ => 0⟩
    let q : LabelledPattern (n.val + 2) := ⟨mask, (0, 0), (0, 0), fun _ => 0⟩
    apply mask_eq_of_adj_eq (S := p) (T := q)
    funext i j
    by_cases hij : i = j
    · subst j
      simp [p, q, LabelledPattern.adjacent]
    · change maskAdj (mapMask H π) i j = maskAdj mask i j
      rw [maskAdj_mapMask]
      exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using (h i j hij).symm)
  · rintro rfl i j _
    simp only [maskAdj_mapMask, decide_eq_true_eq]

/-- Assignments satisfying a set of constraints can be counted by summing
over all masks in that set. The summand is allowed to depend on the mask. -/
theorem sum_by_mask [Fintype V] {n : Fin 6} (S : Finset (ActiveMask n))
    (weight : ActiveMask n → (Fin (n.val + 2) → V) → ℝ) :
    (∑ m ∈ S, ∑ π, if RespectsAdjacency H (maskAdj m) π then weight m π else 0) =
      ∑ π, if mapMask H π ∈ S then weight (mapMask H π) π else 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun π _ => by
    simp only [respectsAdjacency_mask_iff, Finset.sum_ite_eq]

end EN.Certificate
