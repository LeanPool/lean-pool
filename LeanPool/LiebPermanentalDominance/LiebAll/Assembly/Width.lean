/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Realize
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Schedule
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.WidthResult
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.ShapeBounds
import LeanPool.LiebPermanentalDominance.Lieb.Rep.Bialternant

/-! # The three width conclusions for a least-height maximizer -/

public section
namespace Lieb.AllOrders
open Finset YoungDiagram Matrix LiebAll.PricesData LiebAll.Cycles
open scoped ComplexOrder

variable {n r q : ℕ}

theorem square_area (p : Nat.Partition n) (hh : (ofPartition p).colLen 0 = r + 1)
    (hrow : ∀ i < r + 1, r + 1 ≤ (ofPartition p).rowLen i) :
    (ofPartition p).rowLen 0 + r*(r+1) ≤ n := by
  have he := YoungAux.card_eq_sum_rowLen (ofPartition p) hh.le
  rw [card_ofPartition,sum_range_succ',add_comm] at he
  refine le_trans ?_ (le_of_eq he.symm)
  exact Nat.add_le_add_left (by
    simpa using sum_le_sum (s := range r) fun i hi =>
      hrow (i+1) (by simpa using mem_range.mp hi)) _

/-- The width bound to use at the extremal diagram's order and height. -/
@[expose] def Narrow (n h q : ℕ) : Prop :=
  (n ≤ 528 → q ≤ LiebAll.Rank.widthBound n h) ∧
  (529 ≤ n → n ≤ 960 → q ≤ LiebAll.Rank.upperWidth n h) ∧
  (961 ≤ n → 1000*q ≤ Mesh.widthFactor n * h)

/-- Coverage of all early and late width violations by regions with realized payments. -/
@[expose] def ValidSchedule : Prop :=
  Realized regions ∧
    (∀ r, 11 ≤ r → r ≤ 29 → early regions r = true) ∧
    (∀ r, 11 ≤ r → r ≤ 78 → late regions r = true)

theorem narrow (hs : ValidSchedule) (p : Nat.Partition n)
    (hh : (ofPartition p).colLen 0 = r + 1) (hq : (ofPartition p).rowLen 0 = q)
    (hr : 11 ≤ r) (hrow : ∀ i < r + 1, r + 1 ≤ (ofPartition p).rowLen i)
    (A : Matrix (Fin n) (Fin n) ℂ) (ha : A.PosSemidef)
    (hmax : ∀ ν : Nat.Partition n, (normImmanant ν A).re ≤ (normImmanant p A).re)
    (hmin : ∀ ν : Nat.Partition n, (normImmanant ν A).re = (normImmanant p A).re →
      (ofPartition p).colLen 0 ≤ (ofPartition ν).colLen 0)
    (hsharp : 250*q < 1019*r) : Narrow n (r+1) q := by
  obtain ⟨hl,hu⟩ := Shape.area_bounds p hh hrow hq.le
  rw [← sq] at hl
  have hsum := square_area p hh hrow
  rw [hq] at hsum
  have hq' := (hrow 0 (by omega)).trans_eq hq
  have hn : covers regions n r q ≠ true := fun h =>
    width_of_cover p hh hq hr hrow A ha hmax hmin (cover_of_realized hs.1 (by omega) h)
  have hsmall (h : n ≤ 960) : q ≤ lowerWidth n r := by
    have hr' : r ≤ 29 := by nlinarith
    exact le_of_not_gt fun hw => hn (early_sound (hs.2.1 _ hr hr') hl h hq' hsum hu hsharp hw)
  refine ⟨fun h => ?_, fun h₁ h₂ => ?_, fun h => ?_⟩
  · simpa only [lowerWidth,ite_eq_left h] using hsmall (by omega)
  · simpa only [lowerWidth,ite_eq_right (by omega : ¬n ≤ 528)] using hsmall h₂
  · by_cases h₁ : 6399 < n
    · rw [Mesh.widthFactor,ite_eq_right (by omega : ¬n ≤ 1295),
        ite_eq_right (by omega : ¬n ≤ 2400),ite_eq_right (by omega : ¬n ≤ 6399)]
      omega
    have hr' : r ≤ 78 := by nlinarith
    exact le_of_not_gt fun hw => hn (late_sound (hs.2.2 _ hr hr') hsum hu hsharp hw)

end Lieb.AllOrders
