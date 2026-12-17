/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Frozen.NormImmanant
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Permanent

import LeanPool.LiebPermanentalDominance.Lieb.Assembly.QualAssembly
import LeanPool.LiebPermanentalDominance.Lieb.BoundedBox.WeakPeeling
import LeanPool.LiebPermanentalDominance.Lieb.BoundedBox.WidthDropTwentyFinal

/-!
# Provider for `Lieb.exists_normImmanant_le_permanent`

Assembles the bounded-box reduction (`WeakPeeling` height descent + `WidthDropTwentyFinal`
`C_* = 20` width drop) with the qualitative 20-band assembly (`QualAssembly`) to prove
`Lieb.Provider.exists_normImmanant_le_permanent`, discharging the headline theorem
`Lieb/Frozen/DominanceEventually.lean`.
-/

public section

namespace Lieb.Provider

open scoped ComplexOrder

private theorem colLen_zero_ofPartition {n : ℕ} (p : Nat.Partition n) :
    (YoungDiagram.ofPartition p).colLen 0 = p.parts.card := by
  rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    Multiset.length_sort]

private theorem rowLen_mem_parts_ofPartition {n : ℕ} (p : Nat.Partition n) {i : ℕ}
    (hi : i < (YoungDiagram.ofPartition p).colLen 0) :
    (YoungDiagram.ofPartition p).rowLen i ∈ p.parts := by
  have hlen : i < (YoungDiagram.ofPartition p).rowLens.length := by
    rwa [YoungDiagram.length_rowLens]
  have hmem : (YoungDiagram.ofPartition p).rowLens[i] ∈
      (YoungDiagram.ofPartition p).rowLens := List.getElem_mem hlen
  rw [YoungDiagram.get_rowLens] at hmem
  rwa [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.mem_sort] at hmem

/-- Provider theorem for the frozen qualitative root `Lieb.exists_normImmanant_le_permanent`. -/
theorem exists_normImmanant_le_permanent :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
      ∀ p : Nat.Partition n,
        (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
          (normImmanant p A).re ≤ A.permanent.re := by
  refine Lieb.exists_normImmanant_le_permanent_of_boundedBox (20 : ℝ) (by norm_num) ?_
  intro n hn A hA _hdiag ⟨q, hq⟩
  obtain ⟨p, hmax, _hmin, hparts, hh2⟩ := Lieb.exists_boundedHeight_maximizer hn hA
  have hp_gt : A.permanent.re < (normImmanant p A).re := lt_of_lt_of_le hq (hmax q)
  have hcol : (YoungDiagram.ofPartition p).colLen 0 = p.parts.card := colLen_zero_ofPartition p
  have hsq : (YoungDiagram.ofPartition p).colLen 0 * (YoungDiagram.ofPartition p).colLen 0 ≤ n := by
    rw [hcol, ← sq]; exact hh2
  have hrow : ∀ i < (YoungDiagram.ofPartition p).colLen 0,
      (YoungDiagram.ofPartition p).colLen 0 ≤ (YoungDiagram.ofPartition p).rowLen i := by
    intro i hi
    rw [hcol]
    exact hparts _ (rowLen_mem_parts_ofPartition p hi)
  have hnotwide : ¬ ((YoungDiagram.ofPartition p).colLen 0 ≤ 2 ∨
      20 * ((YoungDiagram.ofPartition p).colLen 0 - 1) ≤
        (YoungDiagram.ofPartition p).rowLen 0) := by
    intro hwide
    exact not_lt.mpr (Lieb.normImmanant_le_permanent_of_wide_twenty n A hA p hwide) hp_gt
  have hW_lt : (YoungDiagram.ofPartition p).rowLen 0 < 20 *
    (YoungDiagram.ofPartition p).colLen 0 := by
    omega
  have hcol_le_sqrt : ((YoungDiagram.ofPartition p).colLen 0 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast hsq
  have hW_le : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ 20 * Real.sqrt (n : ℝ) := by
    have h1 : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤
        20 * ((YoungDiagram.ofPartition p).colLen 0 : ℝ) := by
      exact_mod_cast le_of_lt hW_lt
    linarith
  exact ⟨p, hsq, hrow, hW_le, hp_gt⟩

end Lieb.Provider
