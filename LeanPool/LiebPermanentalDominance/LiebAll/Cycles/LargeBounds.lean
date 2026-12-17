/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.LargeTests
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Peel

/-! # Combining the shape and support estimates above order 528 -/

public section

namespace LiebAll.Cycles.Shape

open Lieb Tableau Bands Real YoungDiagram

variable {n h : ℕ}

theorem largeTest_sound (p : Nat.Partition n) (he : (ofPartition p).colLen 0 = h)
    (hl : 529 ≤ n) (hu : n ≤ 960) (hh : 12 ≤ h)
    (hrow : ∀ i < h, h ≤ (ofPartition p).rowLen i)
    (hwide : (ofPartition p).rowLen 0 ≤ Rank.upperWidth n h)
    (ht : largeTest n h = true) :
    Bounds p (largeDatum n) (largeFor n).cell := by
  obtain ⟨hs,hw⟩ := area_bounds p he hrow hwide
  simp only [largeTest, ite_eq_left (And.intro hs hw), Bool.and_eq_true_iff] at ht
  obtain ⟨⟨hd,hz⟩,hk⟩ := ht
  apply bounds_of_tests p he (by omega) hrow hwide hd hz
  rw [(largeFor_mem hl hu).2.2.2, div_self (Nat.cast_pos.mpr Cell.scale_pos).ne', one_mul]
  exact looseCheck_sound (ofPartition p) (card_ofPartition p) he.le hh hs
    (fun i => hrow _ i.isLt) hwide hk

theorem immanant_le_large_of_checks (p : Nat.Partition n) (he : (ofPartition p).colLen 0 = h)
    (hl : 529 ≤ n) (hu : n ≤ 960) (hh : 12 ≤ h)
    (hrow : ∀ i < h, h ≤ (ofPartition p).rowLen i)
    (hwide : (ofPartition p).rowLen 0 ≤ Rank.upperWidth n h)
    (hshort : (largeDatum n).Spec p → Short p (largeFor n).cell (largeFor n).target)
    {A : Matrix (Fin n) (Fin n) ℂ} (hdiag : ∀ i, A i i = 1)
    {H x : ℝ} (hH : 0 ≤ H) (hx : 0 ≤ x)
    (hsigned : SignedHypothesis A H x (15 / 4) (matchCap n))
    (ht : largeTest n h = true) (hc : (largeFor n).Checked) :
    ∃ m : ℕ, n ≤ m ∧ (normImmanant p A).re ≤ exp (H + envelope m x) := by
  obtain ⟨hd,hA,hU,hG,hZ⟩ := largeTest_sound p he hl hu hh hrow hwide ht
  obtain ⟨hE,hk⟩ := hshort hd
  obtain ⟨hlo,hhi,hm,_⟩ := largeFor_mem hl hu
  obtain ⟨hv,hc,hf⟩ := hc
  exact ⟨_,hm,immanant_le_medium hv hc hf p (by omega) hlo hhi hm
    hdiag hH hx hsigned hA hU hG hZ hE hk⟩

end LiebAll.Cycles.Shape
