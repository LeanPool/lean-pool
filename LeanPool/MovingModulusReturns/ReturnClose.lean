/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MovingModulusReturns.ReturnDefs

public section

/-!
# Closing a return window

Only the first two positions need agreement after translation by p.
CarryBridge.seqTransfer propagates the scaled identity by recurrence
through the remaining positions before applying the window exclusion.
-/

namespace ReturnWindow
open CarryBridge

/-- The recurrence uses p triples. The strict band is needed only at
their starting positions, and the two seam identities only at the heads. -/
theorem closeHeads {s D p : Int} {z : Int → Int}
    (ss : 1 ≤ s) (dp : 0 < D) (pp : 0 < p)
    (recZ : Rec s (s+p+1) z (carry D))
    (band : ∀ i, s ≤ i → i < s+p → 0 ≤ z i ∧ z i < D)
    (heads : ∀ j, (j = s ∨ j = s+1) →
      z (j+p) = z j ∧ err D z (j+p) = err D z j) : False := by
  apply CarryBridge.seqTransfer (s := s) (p := p) (D := D) (U := z) ss pp dp
  · intro i lo hi
    exact ⟨recZ i lo (by omega), band i lo hi⟩
  · intro j hj
    obtain ⟨hz, he⟩ := heads j hj
    refine ⟨hz, ?_⟩
    unfold err at he
    rw [hz, Int.add_mul j p (z j)] at he
    rw [Int.mul_sub]
    omega

theorem close {s t D p : Int} {z : Int → Int}
    (ss : 2 ≤ s) (dp : 0 < D) (pp : 0 < p) (len : s+p+1 ≤ t)
    (recZ : Rec s t z (carry D))
    (band : ∀ i, s ≤ i → i ≤ t → 0 ≤ z i ∧ z i < D)
    (per : ∀ i, s ≤ i → i+p ≤ t → z (i+p) = z i)
    (same : ∀ i, s ≤ i → i+p ≤ t → err D z (i+p) = err D z i) : False := by
  apply closeHeads (s := s) (p := p) (D := D) (z := z) (by omega) dp pp
  · intro i lo hi
    exact recZ i lo (by omega)
  · intro i lo hi
    exact band i lo (by omega)
  · intro j hj
    have lo : s ≤ j := by omega
    have hi : j+p ≤ t := by omega
    exact ⟨per j lo hi, same j lo hi⟩

end ReturnWindow
