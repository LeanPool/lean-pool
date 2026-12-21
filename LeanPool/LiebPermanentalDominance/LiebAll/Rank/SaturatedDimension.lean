/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness

/-! # The proportion of a Schur module at minimum last-coordinate occupancy -/
open Equiv MonoidAlgebra Finset Matrix MeasureTheory
open Lieb Lieb.SWD Lieb.Durfee.HD7
open scoped ComplexOrder
namespace Lieb.Durfee

variable {N d : ℕ}

/-- The Young diagram formed by retaining just the first d rows. -/
public noncomputable def truncateRows (α : YoungDiagram) (d : ℕ) : YoungDiagram :=
  YoungAux.ofRowFun (fun i => if i < d then α.rowLen i else 0)
    (by
      intro i j hij
      by_cases h : j < d
      · simpa [h, hij.trans_lt h] using α.rowLen_anti i j hij
      simp [h]) d (by simp)

public theorem truncateRows_len (α : YoungDiagram) (d i : ℕ) :
    (truncateRows α d).rowLen i = if i < d then α.rowLen i else 0 :=
  YoungAux.rowLen_ofRowFun _ _ _ _ _

public theorem truncateRows_col (α : YoungDiagram) (d : ℕ) :
    (truncateRows α d).colLen 0 ≤ d := by
  rw [← YoungAux.rowLen_eq_zero_iff, truncateRows_len, ite_eq_right (by omega)]

public theorem truncateRows_hor {α : YoungDiagram} (hc : α.colLen 0 ≤ d + 1) :
    IsHorizStripOver (truncateRows α d) α := by
  rw [← interlaces_iff_isHorizStripOver]
  constructor
  · apply YoungAux.le_of_rowLen_le
    intro i
    rw [truncateRows_len]
    split <;> omega
  intro i
  rw [truncateRows_len]
  split
  · exact α.rowLen_anti _ _ (by omega)
  rw [(YoungAux.rowLen_eq_zero_iff _ _).mpr (by omega)]

public theorem truncateRows_card {α : YoungDiagram} (hc : α.colLen 0 ≤ d + 1) :
    (truncateRows α d).card + α.rowLen d = α.card := by
  rw [YoungAux.card_eq_sum_rowLen α hc, YoungAux.card_eq_sum_rowLen _ (truncateRows_col α d),
    sum_range_succ]
  congr 1
  exact sum_congr rfl fun i hi => by rw [truncateRows_len, ite_eq_left (mem_range.mp hi)]

public theorem truncateRows_unique {α η : YoungDiagram} (h : η ≤ α) (hc : η.colLen 0 ≤ d)
    (he : η.card = (truncateRows α d).card) : η = truncateRows α d := by
  have ht : η ≤ truncateRows α d := by
    refine YoungAux.le_of_rowLen_le fun i => ?_
    rw [truncateRows_len]
    split
    · exact YoungAux.rowLen_le_of_le h i
    rw [(YoungAux.rowLen_eq_zero_iff _ _).mpr (by omega)]
  exact le_antisymm ht (YoungDiagram.cells_subset_iff.mpr
    (eq_of_subset_of_card_le (YoungDiagram.cells_subset_iff.mp ht) he.ge).symm.subset)

private theorem prod_last (f : Fin (d + 1) → Fin (d + 1) → ℝ) :
    (∏ i, ∏ j ∈ Ioi i, f i j) =
      (∏ i : Fin d, ∏ j ∈ Ioi i, f i.castSucc j.castSucc) *
        ∏ i : Fin d, f i.castSucc (Fin.last d) := by
  rw [Fin.prod_univ_castSucc, show Ioi (Fin.last d) = ∅ by ext; simp [Fin.le_last],
    prod_empty, mul_one, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [← filter_lt_eq_Ioi, prod_filter]
  rw [Fin.prod_univ_castSucc]
  simp

/-- The product of lower fractional bounds associated with the truncated diagram. -/
public noncomputable def minFraction (α : YoungDiagram) (d : ℕ) : ℝ :=
  ∏ i : Fin d, ((d-i.val : ℕ) : ℝ) / ((α.rowLen i + (d-i.val) - α.rowLen d : ℕ) : ℝ)

public theorem truncateRows_schur {α : YoungDiagram} (hc : α.colLen 0 ≤ d + 1) :
    schurPoly (truncateRows α d) (fun _ : Fin d => (1 : ℝ)) =
    minFraction α d * schurPoly α (fun _ : Fin (d+1) => (1 : ℝ)) := by
  rw [schurPoly_ones_eq_weyl _ (truncateRows_col _ _), schurPoly_ones_eq_weyl _ hc,
    prod_last, prod_last (fun i j => ((j.val-i.val : ℕ) : ℝ))]
  have hi : ∀ i j : Fin d, shiftedRowLen α (d+1) i.castSucc -
      shiftedRowLen α (d+1) j.castSucc = shiftedRowLen (truncateRows α d) d i -
      shiftedRowLen (truncateRows α d) d j := by
    intro i j
    simp only [shiftedRowLen, truncateRows_len, Fin.val_castSucc, i.isLt, j.isLt, ↓reduceIte]
    omega
  have he : ∀ i : Fin d, shiftedRowLen α (d+1) i.castSucc - shiftedRowLen α (d+1) (Fin.last d) =
      α.rowLen i + (d-i.val) - α.rowLen d := by
    intro i
    simp [shiftedRowLen]
  have h1 : (∏ i : Fin d, ((d-i.val : ℕ) : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (by omega)
  have h2 : (∏ i : Fin d, ((α.rowLen i + (d-i.val) - α.rowLen d : ℕ) : ℝ)) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr ?_
    have := α.rowLen_anti i d i.isLt.le
    omega
  simp only [hi, he, minFraction, prod_div_distrib, Fin.val_castSucc, Fin.val_last]
  rw [mul_div_mul_comm, ← mul_assoc, mul_comm (_ / _) (_ / _), mul_assoc, div_mul_div_cancel₀ h2,
    div_self h1, mul_one]

end Lieb.Durfee
