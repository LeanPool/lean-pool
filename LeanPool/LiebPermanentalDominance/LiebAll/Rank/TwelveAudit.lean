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

abbrev Offer := ℕ × ℕ × ℕ
abbrev Plan := List Offer

@[expose] def choices : List ℕ → List (List ℕ)
  | [] => [[]]
  | x::xs =>
    let sub := choices xs
    (sub.map (x :: ·)) ++ sub.filter (fun Y => !(x-1 ∈ Y))

@[expose] def value (T : Finset ℕ) (i : ℕ) := ((∏ x ∈ T, (i+x) : ℕ) : ℚ)

@[expose] def coeff (T : Finset ℕ) (k : ℕ) :=
  diff 12 T.card k (value T) / ((T.card-k).factorial : ℚ)

@[expose] def gap (T : Finset ℕ) :=
  value T 22 / up 10 T.card - (-1)^T.card * value T 0 / down 12 T.card

@[expose] def adjust (T : Finset ℕ) (b : ℕ) : ℚ :=
  if b = 0 then 1 else
    1 / ((35-T.card : ℕ) : ℚ) * ((∏ x ∈ T, (22-x) : ℕ) : ℚ) / ((∏ x ∈ T, (23-x) : ℕ) : ℚ)

@[expose] def moment (T : Finset ℕ) (b k : ℕ) : ℚ :=
  (∑ i ∈ range (k+1), (-1 : ℚ)^(k-i) * (k.choose i) *
    ((∏ x ∈ T, (23-b+i-x) : ℕ) : ℚ)) / k.factorial

@[expose] def estimate (T : Finset ℕ) (b k x : ℕ) : ℚ :=
  if x+1 ∈ T then 0 else
  let m := moment (T.erase x) b (k-1)
  let a := (((11 : ℕ).choose (k-1) : ℚ))^3
  let u := (Nat.sqrt ((a.num.toNat * m.den * 10^32) / (a.den * m.num.toNat)) : ℚ) / 10^16
  if u^2 * m ≤ a then u else 0

@[expose] def gain (T : Finset ℕ) (b k : ℕ) : ℚ :=
  ((∑ x ∈ T, if x+1 ∈ T then 0 else sw {x} T * estimate T b k x) / k)^2 / ((12 : ℕ).choose k : ℚ)

@[expose] def payment (T : Finset ℕ) (P : Plan) :=
  (P.map fun ⟨b,k,p⟩ => (p : ℚ) * adjust T b * coeff T k).sum

@[expose] def credit (T : Finset ℕ) (P : Plan) :=
  (P.map fun ⟨b,k,p⟩ => (p : ℚ) * adjust T b * gain T b k).sum

end LiebAll.Rank.Twelve
