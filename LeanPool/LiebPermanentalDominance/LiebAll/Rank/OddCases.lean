/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.OddTree

/-! # Scalar tests for widths eleven and thirteen -/
public section
namespace LiebAll.Rank
open Finset

/-- Shares of the degree-one price by position of the omitted content. -/
@[expose] def share (j : ℕ) : ℚ :=
  if j = 0 then 1/2 else if j = 1 then 1/3 else if j = 2 then 1/6 else 0

@[expose] def position (S : Finset ℕ) (u : ℕ) : ℕ := (S.filter (· < u)).card

@[expose] def sw (J S : Finset ℕ) : ℚ :=
  ∏ x ∈ J, ∏ y ∈ S \ J, (1 + 1 / ((x : ℚ) - y))

@[expose] def tw (q : ℕ) (J S : Finset ℕ) : ℚ :=
  sw J S * ∏ y ∈ J, (((2*q-1 : ℕ) : ℚ) - y)

@[expose] def oddGain (q : ℕ) (Y Z : Finset ℕ) : ℚ :=
  let X : Finset ℕ := {2*q-2}
  sw X Y / Y.card * tw q X Z * (∏ y ∈ Y, ((y : ℚ)+1)) /
    (tw q Y Z * q.choose Y.card)

@[expose] def ownFactor (Y : Finset ℕ) : ℚ := ∏ y ∈ Y, (((y : ℚ)+2)/(y+1))

@[expose] def badCost (q : ℕ) (Y : Finset ℕ) : ℚ :=
  (∑ x ∈ Y, ((q : ℚ)+x)) - 6 * (evals Y (10+q) / up 10 Y.card -
    evals Y 0 / down q Y.card)

@[expose] def oddLeaf (q : ℕ) (Y : Finset ℕ) : Bool :=
  decide (badCost q Y ≤ 0) ||
    (decide (2*q-2 ∈ Y ∧ 0 < sw {2*q-2} Y) &&
    (List.range (2*q-1)).all fun u =>
      let Z := insert u Y
      decide (u < q-10 ∨ u ∈ Y ∨ sw Y Z = 0 ∨
        (0 ≤ oddGain q Y Z ∧ badCost q Y ≤ share (position Z u) * oddGain q Y Z * ownFactor Y)))

@[expose] def otherSizes (q : ℕ) : Bool :=
  (List.range (q+1)).all fun i =>
    decide (i = q-1) || (List.range (i+1)).all (cornerCheck q 10 6 i)

theorem other_odd {q : ℕ} (hq : q = 11 ∨ q = 13) : otherSizes q = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem tree_eleven : oddTree 11 (oddLeaf 11) = true := by decide +kernel

theorem tree_thirteen : oddTree 13 (oddLeaf 13) = true := by decide +kernel

end LiebAll.Rank
