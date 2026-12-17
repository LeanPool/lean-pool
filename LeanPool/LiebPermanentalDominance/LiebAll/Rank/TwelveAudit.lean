/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveSamples
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.OddShift
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Differences

/-! # Certificates for the remaining width-twelve types -/
public section
namespace LiebAll.Rank.Twelve
open Finset

/-- A filter choice, coefficient index and integer charge for one width-twelve payment. -/
abbrev Offer := ℕ × ℕ × ℕ
/-- An ordered list of offers to be combined in a width-twelve payment. -/
abbrev Plan := List Offer

/-- Enumerates sublists, forbidding omission of x when x−1 is selected in the tail. -/
@[expose] def choices : List ℕ → List (List ℕ)
  | [] => [[]]
  | x::xs =>
    let sub := choices xs
    (sub.map (x :: ·)) ++ sub.filter (fun Y => !(x-1 ∈ Y))

/-- The shifted product associated with a width-twelve strip. -/
@[expose] def value (T : Finset ℕ) (i : ℕ) := ((∏ x ∈ T, (i+x) : ℕ) : ℚ)

/-- The rational Newton coefficient of the width-twelve strip product. -/
@[expose] def coeff (T : Finset ℕ) (k : ℕ) :=
  diff 12 T.card k (value T) / ((T.card-k).factorial : ℚ)

/-- The difference of normalized shifted and reflected products at width twelve. -/
@[expose] def gap (T : Finset ℕ) :=
  value T 22 / up 10 T.card - (-1)^T.card * value T 0 / down 12 T.card

/-- The factor that adjusts a coefficient charge when the filter is used. -/
@[expose] def adjust (T : Finset ℕ) (b : ℕ) : ℚ :=
  if b = 0 then 1 else
    1 / ((35-T.card : ℕ) : ℚ) * ((∏ x ∈ T, (22-x) : ℕ) : ℚ) / ((∏ x ∈ T, (23-x) : ℕ) : ℚ)

/-- The reflected finite-difference moment at the selected filter and coefficient index. -/
@[expose] def moment (T : Finset ℕ) (b k : ℕ) : ℚ :=
  (∑ i ∈ range (k+1), (-1 : ℚ)^(k-i) * (k.choose i) *
    ((∏ x ∈ T, (23-b+i-x) : ℕ) : ℚ)) / k.factorial

/-- The contribution of a tip to the gain estimate, with zero when the next site is occupied. -/
@[expose] def estimate (T : Finset ℕ) (b k x : ℕ) : ℚ :=
  if x+1 ∈ T then 0 else
  let m := moment (T.erase x) b (k-1)
  let a := (((11 : ℕ).choose (k-1) : ℚ))^3
  let u := (Nat.sqrt ((a.num.toNat * m.den * 10^32) / (a.den * m.num.toNat)) : ℚ) / 10^16
  if u^2 * m ≤ a then u else 0

/-- The squared weighted tip estimate normalized by the number of marks of size k. -/
@[expose] def gain (T : Finset ℕ) (b k : ℕ) : ℚ :=
  ((∑ x ∈ T, if x+1 ∈ T then 0 else sw {x} T * estimate T b k x) / k)^2 / ((12 : ℕ).choose k : ℚ)

/-- The sum of adjusted Newton charges for the offers of a plan. -/
@[expose] def payment (T : Finset ℕ) (P : Plan) :=
  (P.map fun ⟨b,k,p⟩ => (p : ℚ) * adjust T b * coeff T k).sum

/-- The sum of adjusted gains credited to the offers of a plan. -/
@[expose] def credit (T : Finset ℕ) (P : Plan) :=
  (P.map fun ⟨b,k,p⟩ => (p : ℚ) * adjust T b * gain T b k).sum

end LiebAll.Rank.Twelve
