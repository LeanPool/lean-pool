/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.RecoveringCocycle
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.JacobianBoxSum
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.CocycleSpan
public import LeanPool.LPPCommonDirection.Busemann.Geometry.CocycleSoutheastOrder
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CocycleSpans
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CocycleChainPotentials
import Mathlib.Tactic

/-!
# Jacobian bounds along ordered cocycle chains

A Jacobian with a middle cocycle from an ordered chain is bounded by a sum over adjacent chain
pairs. Summing over a box gives the quadratic cocycle-span bound used in Proposition 6.3 of
*Geodesics with a common direction in the planar corner growth model*.
-/

public section

open LPP.Busemann LPPDifferentiability
open scoped BigOperators

namespace LPP.NoThreeGeodesics

/--
Equation `eq:count-face`: a witness between two ordered endpoints is bounded by the sum of the
Jacobians from each chain edge to the upper endpoint.
-/
theorem discreteJacobian_le_sum_chain {ω : WeightEnvironment} (m l : ℕ)
    (B : ℕ → RecoveringCocycle ω)
    (horder : ∀ i j, i ≤ j → j ≤ m → cocycleSoutheastLE (B i).val (B j).val)
    (hl : l ≤ m) (z : Lattice) :
    discreteJacobian (B 0).val (B l).val (B m).val z ≤ ∑ i ∈ Finset.range m,
        discreteJacobian (B i).val (B (i + 1)).val (B m).val z := by
  let finiteChain : Fin (m + 1) → RecoveringCocycle ω := fun i => B i.val
  let phiEastIncrement (i : ℕ) : ℝ :=
    if hi : i < m then
      chainPhi finiteChain ⟨i, hi⟩ z - chainPhi finiteChain ⟨i, hi⟩ (z - e₁)
    else 0
  let phiSouthIncrement (i : ℕ) : ℝ :=
    if hi : i < m then
      chainPhi finiteChain ⟨i, hi⟩ (z - e₂) - chainPhi finiteChain ⟨i, hi⟩ z
    else 0
  let psiSouthIncrement (i : ℕ) : ℝ :=
    if hi : i + 1 < m then
      chainPsi finiteChain ⟨i + 1, hi⟩ (z - e₂) - chainPsi finiteChain ⟨i + 1, hi⟩ z
    else 0
  have hPhiEast (i : ℕ) (hi : i < m) : phiEastIncrement i =
        (B i).val (z - e₁) z - (B (i + 1)).val (z - e₁) z := by
    simp only [phiEastIncrement, dite_eq_left hi]
    simpa [finiteChain] using chainPhi_sub_eq_field finiteChain ⟨i, hi⟩ (z - e₁) z
  have hPhiSouth (i : ℕ) (hi : i < m) : phiSouthIncrement i =
        (B (i + 1)).val (z - e₂) z - (B i).val (z - e₂) z := by
    simp only [phiSouthIncrement, dite_eq_left hi]
    have h := chainPhi_sub_eq_field finiteChain ⟨i, hi⟩ (z - e₂) z
    simpa [finiteChain, Fin.val_succ, Fin.val_castSucc] using congrArg Neg.neg h
  have hPsiSouth (i : ℕ) (hi : i < m) :
      psiSouthIncrement i =
        (B m).val (z - e₂) z - (B (i + 1)).val (z - e₂) z := by
    by_cases hi' : i + 1 < m
    · simp only [psiSouthIncrement, dite_eq_left hi']
      have h := chainPsi_sub_eq_field finiteChain ⟨i + 1, hi'⟩ (z - e₂) z
      simpa [finiteChain, Fin.val_succ, Fin.val_castSucc, Fin.val_last] using
        congrArg Neg.neg h
    · have hLast : i + 1 = m := by omega
      simp [psiSouthIncrement, hLast]
  -- Southeast order makes each east and south increment nonnegative.
  have hPhiEastNonneg (i : ℕ) (hi : i < m) : 0 ≤ phiEastIncrement i := by
    rw [hPhiEast i hi]
    have h := (horder i (i + 1) (Nat.le_succ i) (by omega) (z - e₁)).1
    have hedge : (B (i + 1)).val (z - e₁) z ≤ (B i).val (z - e₁) z := by
      simpa only [latticeEast, sub_add_cancel] using h
    exact sub_nonneg.mpr hedge
  have hPhiSouthNonneg (i : ℕ) (hi : i < m) : 0 ≤ phiSouthIncrement i := by
    rw [hPhiSouth i hi]
    have h := (horder i (i + 1) (Nat.le_succ i) (by omega) (z - e₂)).2
    have hedge : (B i).val (z - e₂) z ≤ (B (i + 1)).val (z - e₂) z := by
      simpa only [latticeNorth, sub_add_cancel] using h
    exact sub_nonneg.mpr hedge
  -- The first potential sum telescopes to the left factor of the witness Jacobian.
  have hPhiEastTel :
      (∑ i ∈ Finset.range l, phiEastIncrement i) =
        (B 0).val (z - e₁) z - (B l).val (z - e₁) z := by
    calc
      _ = ∑ i ∈ Finset.range l,
          ((B i).val (z - e₁) z - (B (i + 1)).val (z - e₁) z) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i < l := Finset.mem_range.mp hi
        exact hPhiEast i (lt_of_lt_of_le hi' hl)
      _ = _ := Finset.sum_range_sub' (fun i => (B i).val (z - e₁) z) l
  -- The second potential sum telescopes from the witness to the terminal field.
  have hPhiSouthTel (a : ℕ) (ha : a ≤ m) :
      (∑ j ∈ Finset.range (m - a), phiSouthIncrement (a + j)) =
        (B m).val (z - e₂) z - (B a).val (z - e₂) z := by
    calc
      _ = ∑ j ∈ Finset.range (m - a),
          ((B (a + j + 1)).val (z - e₂) z - (B (a + j)).val (z - e₂) z) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j < m - a := Finset.mem_range.mp hj
        exact hPhiSouth (a + j) (by omega)
      _ = _ := by
        have hsum := Finset.sum_range_sub
          (fun j => (B (a + j)).val (z - e₂) z) (m - a)
        have hEnd : a + (m - a) = m := by omega
        simpa [Nat.add_assoc, hEnd] using hsum
  have hPhiSouthIco (a : ℕ) (ha : a ≤ m) :
      (∑ k ∈ Finset.Ico a m, phiSouthIncrement k) =
        (B m).val (z - e₂) z - (B a).val (z - e₂) z := by
    rw [Finset.sum_Ico_eq_sum_range]
    exact hPhiSouthTel a ha
  -- The remaining south sum is the named terminal potential increment.
  have hPsiTail (i : ℕ) (hi : i < m) : psiSouthIncrement i = ∑ j ∈ Finset.range (m - (i + 1)),
          phiSouthIncrement (i + 1 + j) := by
    calc
      psiSouthIncrement i =
          (B m).val (z - e₂) z - (B (i + 1)).val (z - e₂) z := hPsiSouth i hi
      _ = _ := (hPhiSouthTel (i + 1) (by omega)).symm
  -- The witness terms form the rectangle of indices before and after the witness.
  let witnessRectangle : Finset (ℕ × ℕ) :=
    (Finset.range l).product (Finset.Ico l m)
  let pairMap : ℕ × ℕ → Σ i : ℕ, ℕ := fun p => ⟨p.1, p.2⟩
  let witnessPairs : Finset (Σ i : ℕ, ℕ) := witnessRectangle.image pairMap
  let orderedPairs : Finset (Σ i : ℕ, ℕ) :=
    (Finset.range m).sigma (fun i => Finset.Ico (i + 1) m)
  have hPairMapInj : Function.Injective pairMap := by
    intro p q hpq
    apply Prod.ext
    · simpa [pairMap] using congrArg Sigma.fst hpq
    · simpa [pairMap] using congrArg Sigma.snd hpq
  have hRectangleProduct :
      (∑ i ∈ Finset.range l, phiEastIncrement i) *
          (∑ k ∈ Finset.Ico l m, phiSouthIncrement k) =
        ∑ p ∈ witnessRectangle, phiEastIncrement p.1 * phiSouthIncrement p.2 := by
    calc
      _ = ∑ i ∈ Finset.range l, ∑ k ∈ Finset.Ico l m,
          phiEastIncrement i * phiSouthIncrement k :=
        Finset.sum_mul_sum _ _ _ _
      _ = _ := by
        dsimp [witnessRectangle]
        exact (Finset.sum_product (Finset.range l) (Finset.Ico l m)
          (fun p : ℕ × ℕ => phiEastIncrement p.1 * phiSouthIncrement p.2)).symm
  have hWitnessProduct :
      ((B 0).val (z - e₁) z - (B l).val (z - e₁) z) *
          ((B m).val (z - e₂) z - (B l).val (z - e₂) z) =
        ∑ p ∈ witnessRectangle, phiEastIncrement p.1 * phiSouthIncrement p.2 := by
    calc
      _ = (∑ i ∈ Finset.range l, phiEastIncrement i) *
          (∑ k ∈ Finset.Ico l m, phiSouthIncrement k) := by
        rw [← hPhiEastTel, ← hPhiSouthIco l hl]
      _ = _ := hRectangleProduct
  have hWitnessImage :
      (∑ q ∈ witnessPairs, phiEastIncrement q.1 * phiSouthIncrement q.2) =
        ∑ p ∈ witnessRectangle, phiEastIncrement p.1 * phiSouthIncrement p.2 := by
    dsimp [witnessPairs]
    apply Finset.sum_image
    intro p _ q _ hpq
    exact hPairMapInj hpq
  -- Every witness pair lies in the full set of ordered chain indices.
  have hWitnessSubset : witnessPairs ⊆ orderedPairs := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hp := Finset.mem_product.mp hp
    have hi := Finset.mem_range.mp hp.1
    have hk := Finset.mem_Ico.mp hp.2
    apply Finset.mem_sigma.mpr
    dsimp [pairMap]
    exact ⟨Finset.mem_range.mpr (lt_of_lt_of_le hi hl),
      Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt (lt_of_lt_of_le hi hk.1), hk.2⟩⟩
  have hPairNonneg (q : Σ i : ℕ, ℕ) (hq : q ∈ orderedPairs) :
      0 ≤ phiEastIncrement q.1 * phiSouthIncrement q.2 := by
    change q ∈ (Finset.range m).sigma (fun i => Finset.Ico (i + 1) m) at hq
    have hq' := Finset.mem_sigma.mp hq
    exact mul_nonneg
      (hPhiEastNonneg q.1 (Finset.mem_range.mp hq'.1))
      (hPhiSouthNonneg q.2 (Finset.mem_Ico.mp hq'.2).2)
  have hRectangleLe :
      (∑ q ∈ witnessPairs, phiEastIncrement q.1 * phiSouthIncrement q.2) ≤
        ∑ q ∈ orderedPairs, phiEastIncrement q.1 * phiSouthIncrement q.2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hWitnessSubset
    intro q hq _
    exact hPairNonneg q hq
  -- Regroup the full ordered-pair sum by its first chain index.
  have hOrderedRegroup :
      (∑ q ∈ orderedPairs, phiEastIncrement q.1 * phiSouthIncrement q.2) =
        ∑ i ∈ Finset.range m, ∑ k ∈ Finset.Ico (i + 1) m,
          phiEastIncrement i * phiSouthIncrement k := by
    dsimp [orderedPairs]
    rw [Finset.sum_sigma]
  -- Each inner interval is the terminal increment `psiSouthIncrement`.
  have hInnerRegroup (i : ℕ) (hi : i < m) :
      (∑ k ∈ Finset.Ico (i + 1) m,
        phiEastIncrement i * phiSouthIncrement k) =
          phiEastIncrement i * psiSouthIncrement i := by
    calc
      _ = ∑ j ∈ Finset.range (m - (i + 1)),
          phiEastIncrement i * phiSouthIncrement (i + 1 + j) := by
        rw [Finset.sum_Ico_eq_sum_range]
      _ = phiEastIncrement i *
          (∑ j ∈ Finset.range (m - (i + 1)),
            phiSouthIncrement (i + 1 + j)) := by
        rw [← Finset.mul_sum]
      _ = phiEastIncrement i * psiSouthIncrement i := by
        rw [hPsiTail i hi]
  have hOrderedToPsi :
      (∑ q ∈ orderedPairs, phiEastIncrement q.1 * phiSouthIncrement q.2) =
        ∑ i ∈ Finset.range m, phiEastIncrement i * psiSouthIncrement i := by
    rw [hOrderedRegroup]
    apply Finset.sum_congr rfl
    intro i hi
    exact hInnerRegroup i (Finset.mem_range.mp hi)
  -- The two telescoped factors now form the paper's bilinear expansion.
  change ((B 0).val (z - e₁) z - (B l).val (z - e₁) z) *
      ((B m).val (z - e₂) z - (B l).val (z - e₂) z) ≤
    ∑ i ∈ Finset.range m,
      ((B i).val (z - e₁) z - (B (i + 1)).val (z - e₁) z) *
        ((B m).val (z - e₂) z - (B (i + 1)).val (z - e₂) z)
  calc
      _ = ∑ p ∈ witnessRectangle,
          phiEastIncrement p.1 * phiSouthIncrement p.2 := hWitnessProduct
      _ = ∑ q ∈ witnessPairs,
          phiEastIncrement q.1 * phiSouthIncrement q.2 := hWitnessImage.symm
      _ ≤ ∑ q ∈ orderedPairs,
          phiEastIncrement q.1 * phiSouthIncrement q.2 := hRectangleLe
      _ = ∑ i ∈ Finset.range m,
          phiEastIncrement i * psiSouthIncrement i := hOrderedToPsi
      _ = ∑ i ∈ Finset.range m,
          ((B i).val (z - e₁) z - (B (i + 1)).val (z - e₁) z) *
            ((B m).val (z - e₂) z - (B (i + 1)).val (z - e₂) z) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hPhiEast i (Finset.mem_range.mp hi), hPsiSouth i (Finset.mem_range.mp hi)]

/--
Equation `eq:count-face`: the box Jacobian of a witness is bounded by the sum of the chain-edge
box Jacobians with the common upper endpoint.
-/
theorem jacobianBoxSum_le_sum_chain
    {ω : WeightEnvironment} (m l : ℕ)
    (B : ℕ → RecoveringCocycle ω)
    (horder : ∀ i j, i ≤ j → j ≤ m → cocycleSoutheastLE (B i).val (B j).val)
    (hl : l ≤ m) (n : ℕ) :
    jacobianBoxSum (B 0).val (B l).val (B m).val n ≤
      ∑ i ∈ Finset.range m,
        jacobianBoxSum (B i).val (B (i + 1)).val (B m).val n := by
  -- Sum the pointwise expansion over the positive-coordinate box.
  unfold jacobianBoxSum
  calc
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        discreteJacobian (B 0).val (B l).val (B m).val (((i : ℤ) + 1), ((j : ℤ) + 1))) ≤
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range m,
        discreteJacobian (B k).val (B (k + 1)).val (B m).val (((i : ℤ) + 1), ((j : ℤ) + 1)) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact discreteJacobian_le_sum_chain m l B horder hl
        (((i : ℤ) + 1), ((j : ℤ) + 1))
    _ = ∑ k ∈ Finset.range m, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        discreteJacobian (B k).val (B (k + 1)).val (B m).val (((i : ℤ) + 1), ((j : ℤ) + 1)) := by
      calc
        _ = ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range n,
            discreteJacobian (B k).val (B (k + 1)).val (B m).val (((i : ℤ) + 1), ((j : ℤ) +
                1)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_comm]
        _ = _ := by rw [Finset.sum_comm]

/--
Equation `eq:count-face`: the sum of chain-edge box Jacobians is bounded by the square of the
total cocycle span.
-/
theorem sum_jacobianBoxSum_le_cocycleSpan_sq
    {ω : WeightEnvironment} (m : ℕ)
    (B : ℕ → RecoveringCocycle ω)
    (horder : ∀ i j, i ≤ j → j ≤ m → cocycleSoutheastLE (B i).val (B j).val)
    (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ Finset.range m,
      jacobianBoxSum (B i).val (B (i + 1)).val (B m).val n) ≤
      cocycleSpan (B 0).val (B m).val n ^ 2 := by
  let edgeSpan : ℕ → ℝ := fun i => cocycleSpan (B i).val (B (i + 1)).val n
  let tailSpan : ℕ → ℝ := fun i => cocycleSpan (B (i + 1)).val (B m).val n
  let totalSpan : ℝ := cocycleSpan (B 0).val (B m).val n
  -- Additivity telescopes the edge spans to the span of the whole chain.
  have hspan : (∑ i ∈ Finset.range m, edgeSpan i) = totalSpan := by
    calc
      (∑ i ∈ Finset.range m, edgeSpan i) =
          ∑ i ∈ Finset.range m,
            (cocycleSpan (B 0).val (B (i + 1)).val n -
              cocycleSpan (B 0).val (B i).val n) := by
        apply Finset.sum_congr rfl
        intro i hi
        have h := cocycleSpan_add (B 0).val (B i).val (B (i + 1)).val n
        dsimp only [edgeSpan]
        linarith only [h]
      _ = cocycleSpan (B 0).val (B m).val n - cocycleSpan (B 0).val (B 0).val n := by
        exact Finset.sum_range_sub (fun i => cocycleSpan (B 0).val (B i).val n) m
      _ = totalSpan := by simp [totalSpan, cocycleSpan]
  -- Each Green estimate contributes an edge span times its remaining tail span.
  have hgreen (i : ℕ) (hi : i < m) :
      jacobianBoxSum (B i).val (B (i + 1)).val (B m).val n ≤ edgeSpan i * tailSpan i := by
    have horder₁₂ := horder i (i + 1) (Nat.le_succ i) (by omega)
    have horder₂₃ := horder (i + 1) m (by omega) (by omega)
    exact jacobianBoxSum_le_cocycleSpan_mul _ _ _ _
      (B i).property.1 (B (i + 1)).property.1 (B m).property.1
      (B i).property.2 (B (i + 1)).property.2 (B m).property.2 horder₁₂ horder₂₃ n hn
  -- Nonnegative edge spans let each tail be replaced by the full span.
  have hproducts :
      (∑ i ∈ Finset.range m, edgeSpan i * tailSpan i) ≤ totalSpan * totalSpan := by
    calc
      (∑ i ∈ Finset.range m, edgeSpan i * tailSpan i) ≤
          ∑ i ∈ Finset.range m, edgeSpan i * totalSpan := by
        apply Finset.sum_le_sum
        intro i hi
        have him : i < m := Finset.mem_range.mp hi
        have hstep := horder i (i + 1) (Nat.le_succ i) (by omega)
        have hfirst := cocycleSpan_nonneg (B i).val (B (i + 1)).val
          (B i).property.1 (B (i + 1)).property.1 hstep n
        have hprefix := cocycleSpan_nonneg (B 0).val (B (i + 1)).val
          (B 0).property.1 (B (i + 1)).property.1
          (horder 0 (i + 1) (Nat.zero_le _) (by omega)) n
        have hsplit : totalSpan =
            cocycleSpan (B 0).val (B (i + 1)).val n + tailSpan i := by
          dsimp only [totalSpan, tailSpan]
          exact cocycleSpan_add (B 0).val (B (i + 1)).val (B m).val n
        have htail : tailSpan i ≤ totalSpan := by rw [hsplit]; linarith only [hprefix]
        exact mul_le_mul_of_nonneg_left htail hfirst
      _ = (∑ i ∈ Finset.range m, edgeSpan i) * totalSpan := by
        rw [Finset.sum_mul]
      _ = totalSpan * totalSpan := by rw [hspan]
  -- Sum the Green bounds and substitute the telescoped span.
  calc
    (∑ i ∈ Finset.range m,
      jacobianBoxSum (B i).val (B (i + 1)).val (B m).val n) ≤
        ∑ i ∈ Finset.range m, edgeSpan i * tailSpan i := by
      apply Finset.sum_le_sum
      intro i hi
      exact hgreen i (Finset.mem_range.mp hi)
    _ ≤ totalSpan * totalSpan := hproducts
    _ = cocycleSpan (B 0).val (B m).val n ^ 2 := by
      dsimp only [totalSpan]
      ring

end LPP.NoThreeGeodesics
