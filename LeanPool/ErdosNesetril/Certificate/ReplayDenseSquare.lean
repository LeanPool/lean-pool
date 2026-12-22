/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayInteger
public import Mathlib.Data.List.Chain

/-! Reuse a checked expansion of each sparse square vector for all matrix entries. -/

@[expose] public section

namespace EN.Certificate

/-- A vector ordered by coordinate. Its coefficient at each coordinate is
unchanged by this operation. -/
def replayOrderedVector (v : Array (ℕ × ℤ)) : List (ℕ × ℤ) :=
  replaySort (fun a b => decide (a.1 ≤ b.1)) (Nat.log2 v.size + 1) v.toList

theorem coefficient_replayOrderedVector (v : Array (ℕ × ℤ)) (i : ℕ) :
    sparseCoefficient i (replayOrderedVector v) = sparseCoefficient i v.toList := by
  unfold sparseCoefficient replayOrderedVector
  exact ((replaySort_perm _ _ _).map _).sum_eq

/-- Check successive indices of the ordered sparse vector. -/
def replayVectorOrderOK (v : Array (ℕ × ℤ)) : Bool :=
  decide (((replayOrderedVector v).map Prod.fst).IsChain (· < ·))

theorem replayVectorOrderOK_sound (v : Array (ℕ × ℤ)) (h : replayVectorOrderOK v = true) :
    (replayOrderedVector v).Pairwise (fun a b => a.1 < b.1) :=
  List.pairwise_map.mp (List.isChain_iff_pairwise.mp (of_decide_eq_true h))

/-- The dense integer entries read from a single sparse vector. -/
def replayDenseVector (n : ℕ) (v : Array (ℕ × ℤ)) : Array ℤ :=
  (expandVector n (replayOrderedVector v)).toArray

theorem replayDenseVector_get (n : ℕ) (v : Array (ℕ × ℤ))
    (hv : (replayOrderedVector v).Pairwise (fun a b => a.1 < b.1)) (i : ℕ) (hi : i < n) :
    (replayDenseVector n v)[i]?.getD 0 = sparseCoefficient i v.toList := by
  simp only [replayDenseVector, List.getElem?_toArray, expandVector_get _ _ hv _ hi,
    Option.getD_some, coefficient_replayOrderedVector]

/-- Integer data for a square block in its common denominator. -/
def replayDenseSquares (block : CertificateBlock) (n den : ℕ) : List (ℤ × List (Array ℤ)) :=
  block.squares.toList.map fun sq => (scaledWeight den sq, sq.vectors.toList.map
    (replayDenseVector n))

/-- Read a matrix numerator using the previously expanded vectors. -/
def replayDenseNumerator (groups : List (ℤ × List (Array ℤ))) (i j : ℕ) : ℤ :=
  (groups.map fun (q, vs) => (vs.map fun v => q * (v[i]?.getD 0) * (v[j]?.getD 0)).sum).sum

theorem replayDenseNumerator_eq (block : CertificateBlock) (n den i j : ℕ)
    (hsorted : ∀ sq ∈ block.squares.toList, ∀ v ∈ sq.vectors.toList,
      (replayOrderedVector v).Pairwise (fun a b => a.1 < b.1))
    (hi : i < n) (hj : j < n) :
    replayDenseNumerator (replayDenseSquares block n den) i j = replaySquareNumerator block den
      i j := by
  simp only [replayDenseNumerator, replayDenseSquares, replaySquareNumerator, List.map_map,
    Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro sq hsq
  congr 1
  apply List.map_congr_left
  intro v hv
  rw [replayDenseVector_get _ _ (hsorted sq hsq v hv) _ hi,
    replayDenseVector_get _ _ (hsorted sq hsq v hv) _ hj]

end EN.Certificate
