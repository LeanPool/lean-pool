/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.ShapeBounds
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.ShapeChecks
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Finite
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.MidFinite

/-! # Comparison for a peeled shape in orders 144–528 -/

public section

namespace LiebAll.Cycles.Shape

open Lieb Tableau Bands Real YoungDiagram

variable {n h : ℕ}

/-- The short-support inputs consist of the energy through support twenty
and the first ten coefficients at the actual matching factor. -/
@[expose] def Short (p : Nat.Partition n) (z : Cell) (t : Targets) : Prop :=
  (∀ j ≤ 20, Tableau.mass p j ≤ ratio (z.initial j)) ∧
  (∀ k, 1 ≤ k → k ≤ 10 → units * shortCoeff p (matchCap n k) k ≤ t.head k)

theorem valid_of_width (p : Nat.Partition n) (he : (ofPartition p).colLen 0 = h)
    (hl : 144 ≤ n) (hu : n ≤ 528) (hh : 12 ≤ h)
    (hrow : ∀ i < h, h ≤ (ofPartition p).rowLen i)
    (hwide : (ofPartition p).rowLen 0 ≤ Rank.widthBound n h) :
    h*h ≤ n ∧ Valid p h := by
  have hs := (area_bounds p he hrow hwide).1
  exact shapeCheck_sound p he (by omega) hrow hwide (shapeCheck_eq_true hl hu hh hs)

/-- The order and height bounds are enough for the long supports. The
short recurrence uses the same shape data. -/
theorem immanant_le_of_width (p : Nat.Partition n) (he : (ofPartition p).colLen 0 = h)
    (hl : 144 ≤ n) (hu : n ≤ 528) (hh : 12 ≤ h)
    (hrow : ∀ i < h, h ≤ (ofPartition p).rowLen i)
    (hwide : (ofPartition p).rowLen 0 ≤ Rank.widthBound n h)
    (hsmall : n ≤ 219 → (datum n h).Spec p → Short p (cellFor n h) (targets n))
    (hmid : 220 ≤ n → (datum n h).Spec p →
      Short p (midFor n h).cell (midFor n h).target)
    {A : Matrix (Fin n) (Fin n) ℂ} (hdiag : ∀ i, A i i = 1)
    {H x : ℝ} (hH : 0 ≤ H) (hx : 0 ≤ x)
    (hsigned : SignedHypothesis A H x (15 / 4) (matchCap n)) :
    ∃ m : ℕ, n ≤ m ∧ (normImmanant p A).re ≤ exp (H + envelope m x) := by
  obtain ⟨hs,hd,hA,hU,hG,hZ⟩ := valid_of_width p he hl hu hh hrow hwide
  by_cases hn : n ≤ 219
  · obtain ⟨hE,hc⟩ := hsmall hn hd
    simp only [cell, ite_eq_left hn] at hA hU hG hZ
    exact ⟨_, le_top hn, immanant_le hn hh hs p hdiag hH hx hsigned hA hU hG hZ hE hc⟩
  have hn' : 220 ≤ n := by omega
  obtain ⟨hE,hc⟩ := hmid hn' hd
  simp only [cell, ite_eq_right hn] at hA hU hG hZ
  exact ⟨_, (midFor_mem hn' hu hs).2.2,
    immanant_le_mid hn' hu hs p hdiag hH hx hsigned hA hU hG hZ hE hc⟩

end LiebAll.Cycles.Shape
