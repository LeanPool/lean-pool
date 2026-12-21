/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Frozen.NormImmanant
public import LeanPool.LiebPermanentalDominance.Lieb.Frozen.DurfeeRank
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Permanent
import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Eleven
import LeanPool.LiebPermanentalDominance.Lieb.BoundedBox.WeakPeeling
import LeanPool.LiebPermanentalDominance.Lieb.BoundedBox.SharpWidthDrop
import LeanPool.LiebPermanentalDominance.Lieb.Durfee.PurePeeling
import LeanPool.LiebPermanentalDominance.Lieb.Rep.SchurWeyl

/-!
# Necessary conditions for a counterexample to ordinary permanental dominance

Select a maximizer of least height after normalizing the diagonal.
Retain the extremality hypotheses since the sharper width bounds also use them.
-/

public section

namespace Lieb.AllOrders
open scoped ComplexOrder
open YoungDiagram

variable {n : ℕ}

theorem height_eq (p : Nat.Partition n) : (ofPartition p).colLen 0 = p.parts.card := by
  rw [← length_rowLens, rowLens_ofPartition_eq_sort_parts, Multiset.length_sort]

theorem row_mem (p : Nat.Partition n) {i : ℕ} (hi : i < (ofPartition p).colLen 0) :
    (ofPartition p).rowLen i ∈ p.parts := by
  have hlen : i < (ofPartition p).rowLens.length := by rwa [length_rowLens]
  have hmem := List.getElem_mem hlen
  rw [get_rowLens] at hmem
  rwa [rowLens_ofPartition_eq_sort_parts, Multiset.mem_sort] at hmem

/-- For a peeled shape the Durfee rank and height agree. -/
theorem rank_eq_height (p : Nat.Partition n)
    (hrow : ∀ i < (ofPartition p).colLen 0, (ofPartition p).colLen 0 ≤ (ofPartition p).rowLen i) :
    partitionDurfeeRank p = (ofPartition p).colLen 0 := by
  change Durfee.durfeeRank p = _
  refine le_antisymm (Durfee.durfeeRank_le_colLen p) ?_
  by_contra! h
  exact (lt_irrefl _ ((Durfee.lt_durfeeRank_iff p _).mpr (h.trans_le (hrow _ h))))

/-- The extremal shape, at the very same order as the original counterexample.
The lower bound on its height uses only the unconditional theorem through rank eleven. -/
theorem counterexample {A : Matrix (Fin n) (Fin n) ℂ} (hn : 1 ≤ n) (hA : A.PosSemidef)
    {p : Nat.Partition n} (h : A.permanent.re < (normImmanant p A).re) :
    ∃ (B : Matrix (Fin n) (Fin n) ℂ) (q : Nat.Partition n),
      B.PosSemidef ∧ (∀ i, B i i = 1) ∧
      B.permanent.re < (normImmanant q B).re ∧
      (∀ r : Nat.Partition n, (normImmanant r B).re ≤ (normImmanant q B).re) ∧
      (∀ r : Nat.Partition n, (normImmanant r B).re = (normImmanant q B).re →
        (ofPartition q).colLen 0 ≤ (ofPartition r).colLen 0) ∧
      (∀ i < (ofPartition q).colLen 0, (ofPartition q).colLen 0 ≤ (ofPartition q).rowLen i) ∧
      partitionDurfeeRank q = (ofPartition q).colLen 0 ∧
      12 ≤ (ofPartition q).colLen 0 ∧ ((ofPartition q).colLen 0)^2 ≤ n ∧
      250 * (ofPartition q).rowLen 0 < 1019 * ((ofPartition q).colLen 0 - 1) := by
  have hd : ∀ i, A i i ≠ 0 := by
    intro i hi
    rw [normImmanant_eq_zero_of_posSemidef_diag_eq_zero p hA hi,
      permanent_eq_zero_of_posSemidef_diag_eq_zero hA hi] at h
    exact lt_irrefl _ h
  obtain ⟨B, c, hB, hdiag, hc, hi, hp⟩ := psd_reduction_to_corr hA hd
  rw [hi, hp, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h
  obtain ⟨q, hmax, hmin, hparts, hsq⟩ := exists_boundedHeight_maximizer hn hB
  have hgt := ((mul_lt_mul_iff_right₀ hc).mp h).trans_le (hmax p)
  simp only [← height_eq] at hmin hsq hparts
  have hrow := fun i hi => hparts _ (row_mem q (i := i) hi)
  have hr := rank_eq_height q hrow
  refine ⟨B, q, hB, hdiag, hgt, hmax, hmin, hrow, hr, ?_, hsq,
    width_lt_sharp_of_minHeight_maximizer n hn B hB q hgt hmax hmin⟩
  by_contra! hsmall
  exact hgt.not_ge (LiebAll.Rank.normImmanant_le_permanent_of_durfeeRank_le_eleven n q
    (by omega) B hB).2.2

end Lieb.AllOrders
