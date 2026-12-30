/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.MarkedSites
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.JacobianChainBounds
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.JacobianNonnegativity
import Mathlib.Tactic

/-!
# Counting marked vertices in one face

An ordered chain of recovering cocycles bounds the number of marked vertices whose witnesses lie
in that chain. Nonnegativity and the quadratic Jacobian estimate give the one-face count in
Proposition 6.3 of *Geodesics with a common direction in the planar corner growth model*.
-/

public section

open LPPDifferentiability LPP.Busemann
open scoped BigOperators

namespace LPP.NoThreeGeodesics

/--
An ordered recovering chain bounds any selected sites with chain-index Jacobian witnesses,
`eq:count-face`.
-/
theorem one_face_count
    {ω : WeightEnvironment} (m n : ℕ) (δ : ℚ)
    (B : ℕ → RecoveringCocycle ω)
    (horder : ∀ i j, i ≤ j → j ≤ m → cocycleSoutheastLE (B i).val (B j).val)
    (selected : Finset Lattice)
    (hSelected : selected ⊆ positiveBox n)
    (hWitness : ∀ z ∈ selected, ∃ l, l ≤ m ∧
      (δ : ℝ) < J[(B 0).val,(B l).val,(B m).val] z) :
    (δ : ℝ) * (selected.card : ℝ) ≤
      cocycleSpan (B 0).val (B m).val n ^ 2 := by
  -- Each site's strict Jacobian bound expands along the ordered chain.
  have hPointSum :
      (δ : ℝ) * (selected.card : ℝ) ≤
        ∑ z ∈ selected,
          ∑ i ∈ Finset.range m,
            J[(B i).val,(B (i + 1)).val,(B m).val] z := by
    calc
      _ = ∑ _z ∈ selected, (δ : ℝ) := by simp [mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro z hz
        obtain ⟨l, hl, hJ⟩ := hWitness z hz
        exact le_trans (le_of_lt hJ) (discreteJacobian_le_sum_chain m l B horder hl z)
  -- Ordered triples make every added box Jacobian nonnegative.
  have hJNonneg (i : ℕ) (hi : i ∈ Finset.range m) (z : Lattice) :
      0 ≤ J[(B i).val,(B (i + 1)).val,(B m).val] z := by
    have hiLt : i < m := Finset.mem_range.mp hi
    exact discreteJacobian_nonneg_of_southeast_order (B i).val (B (i + 1)).val (B m).val
      (horder i (i + 1) (Nat.le_succ i) (by omega))
      (horder (i + 1) m (by omega) (by omega)) z
  -- Extending the selected sites to the full positive box adds nonnegative terms.
  have hBoxExtension :
      (∑ z ∈ selected,
        ∑ i ∈ Finset.range m,
          J[(B i).val,(B (i + 1)).val,(B m).val] z) ≤
      ∑ z ∈ positiveBox n,
        ∑ i ∈ Finset.range m,
          J[(B i).val,(B (i + 1)).val,(B m).val] z := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hSelected
    intro z _ _
    exact Finset.sum_nonneg fun i hi => hJNonneg i hi z
  -- The site sum is exactly the original range-indexed box sum.
  have hBoxSum :
      (∑ z ∈ positiveBox n,
        ∑ i ∈ Finset.range m,
          J[(B i).val,(B (i + 1)).val,(B m).val] z) =
      ∑ i ∈ Finset.range m,
        jacobianBoxSum (B i).val (B (i + 1)).val (B m).val n := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    calc
      (∑ z ∈ positiveBox n, J[(B i).val,(B (i + 1)).val,(B m).val] z) =
          ∑ p ∈ positiveBoxIndices n,
            J[(B i).val,(B (i + 1)).val,(B m).val] (markedBoxPoint p) := by
        rw [positiveBox]
        apply Finset.sum_image
        intro p _ q _ hpq
        exact markedBoxPoint_injective hpq
      _ = jacobianBoxSum (B i).val (B (i + 1)).val (B m).val n := by
        simp only [positiveBoxIndices]
        simp only [jacobianBoxSum]
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        simp [markedBoxPoint]
  -- Telescoping the two cocycle spans bounds the box sum over the full chain.
  have hQuadratic :
      (∑ i ∈ Finset.range m,
        jacobianBoxSum (B i).val (B (i + 1)).val (B m).val n) ≤
        cocycleSpan (B 0).val (B m).val n ^ 2 := by
    by_cases hn : n = 0
    · subst n
      simp [jacobianBoxSum, cocycleSpan]
    · exact sum_jacobianBoxSum_le_cocycleSpan_sq m B horder n
        (Nat.pos_of_ne_zero hn)
  calc
    (δ : ℝ) * (selected.card : ℝ) ≤
        ∑ z ∈ selected,
          ∑ i ∈ Finset.range m,
            J[(B i).val,(B (i + 1)).val,(B m).val] z := hPointSum
    _ ≤ ∑ z ∈ positiveBox n,
          ∑ i ∈ Finset.range m,
            J[(B i).val,(B (i + 1)).val,(B m).val] z := hBoxExtension
    _ = ∑ i ∈ Finset.range m,
          jacobianBoxSum (B i).val (B (i + 1)).val (B m).val n := hBoxSum
    _ ≤ cocycleSpan (B 0).val (B m).val n ^ 2 := hQuadratic

end LPP.NoThreeGeodesics
