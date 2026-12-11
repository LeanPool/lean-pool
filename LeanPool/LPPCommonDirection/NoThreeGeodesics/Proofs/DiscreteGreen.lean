/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.RecoveringCocycle
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.PhiPotential
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.PsiPotential
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.JacobianBoxSum
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.GreenRectangleArea
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.GreenBoundaryTermMinus
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.GreenBoundaryTermPlus
public import LeanPool.LPPCommonDirection.Busemann.Geometry.CocycleSoutheastOrder
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.GreenBoundarySums
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.PotentialAlgebra
import Mathlib.Tactic

/-!
# Discrete Green identity and boundary bound

Recovery gives a local identity for the discrete Jacobian. Summing over a box gives boundary
circulation, which is bounded by the rectangle determined by the endpoint potential increments.
This supports Lemma 5.1 of *Geodesics with a common direction in the planar corner growth
model*.
-/

public section

open LPPDifferentiability LPP.Busemann
open scoped BigOperators

namespace LPP.NoThreeGeodesics

private theorem green_two_step_identity (φ ψ : Lattice → ℝ) (z w : Lattice) :
    (φ (z - e₂) - φ (z - e₁)) * ψ (z - e₂) -
      (φ w - φ (z - e₁)) * ψ w -
      (φ (z - e₂) - φ w) * ψ (z - e₂) =
      (φ w - φ (z - e₁)) * (ψ (z - e₂) - ψ w) := by
  -- This elementary rearrangement is the two-step identity, `eq:two-step`.
  ring

private theorem potential_grid_order (B C : LatticeField)
    (hB : isAdditive B) (hC : isAdditive C) (horder : cocycleSoutheastLE B C) :
    (∀ i j : ℕ, phiPotential B C ((i : ℤ), (j : ℤ)) ≤
      phiPotential B C (((i + 1 : ℕ) : ℤ), (j : ℤ))) ∧
    (∀ i j : ℕ, phiPotential B C ((i : ℤ), ((j + 1 : ℕ) : ℤ)) ≤
      phiPotential B C ((i : ℤ), (j : ℤ))) := by
  have hmono := phiPotential_is_down_right_nondecreasing B C hB hC horder
  constructor
  · intro i j
    have h := (hmono ((i : ℤ), (j : ℤ))).1
    simpa only [latticeEast, Prod.mk_add_mk, add_zero, Nat.cast_add, Nat.cast_one] using h
  · intro i j
    have h := (hmono ((i : ℤ), ((j + 1 : ℕ) : ℤ))).2
    simpa only [latticeNorth, Prod.mk_sub_mk, sub_zero, Nat.cast_add,
      Nat.cast_one, add_sub_cancel_right] using h

private theorem recovery_cancellation
    (ω : WeightEnvironment) (B₁ B₂ B₃ : LatticeField)
    (hrec₁ : recoversEnvironment ω B₁)
    (hrec₂ : recoversEnvironment ω B₂)
    (hrec₃ : recoversEnvironment ω B₃)
    (horder₁₂ : cocycleSoutheastLE B₁ B₂)
    (horder₂₃ : cocycleSoutheastLE B₂ B₃) (x : Lattice) :
    (B₂ x (x + e₂) - B₁ x (x + e₂)) *
      (B₂ x (x + e₁) - B₃ x (x + e₁)) = 0 := by
  -- If the north difference is nonzero, recovery forces both east edges to the weight.
  by_cases hn : B₂ x (x + e₂) = B₁ x (x + e₂)
  · rw [hn, sub_self, zero_mul]
  · have hstrict : B₁ x (x + e₂) < B₂ x (x + e₂) :=
      lt_of_le_of_ne (horder₁₂ x).2 (Ne.symm hn)
    have hweight₁ : ω x ≤ B₁ x (x + e₂) := by
      rw [← hrec₁ x]
      exact min_le_right _ _
    have hnorth : ω x < B₂ x (x + e₂) := hweight₁.trans_lt hstrict
    have heast₂ : B₂ x (x + e₁) = ω x := by
      rcases le_total (B₂ x (x + e₁)) (B₂ x (x + e₂)) with h | h
      · simpa only [min_eq_left h] using hrec₂ x
      · have hw := hrec₂ x
        rw [min_eq_right h] at hw
        exact False.elim ((ne_of_lt hnorth) hw.symm)
    have hweight₃ : ω x ≤ B₃ x (x + e₁) := by
      rw [← hrec₃ x]
      exact min_le_left _ _
    have heast₃ : B₃ x (x + e₁) = ω x :=
      le_antisymm (heast₂ ▸ (horder₂₃ x).1) hweight₃
    rw [heast₂, heast₃, sub_self, mul_zero]

private theorem green_plaquette
    (ω : WeightEnvironment) (B₁ B₂ B₃ : LatticeField)
    (hadd₁ : isAdditive B₁) (hadd₂ : isAdditive B₂) (hadd₃ : isAdditive B₃)
    (hrec₁ : recoversEnvironment ω B₁)
    (hrec₂ : recoversEnvironment ω B₂)
    (hrec₃ : recoversEnvironment ω B₃)
    (horder₁₂ : cocycleSoutheastLE B₁ B₂)
    (horder₂₃ : cocycleSoutheastLE B₂ B₃) (i j : ℤ) :
    let φ := phiPotential B₁ B₂
    let ψ := psiPotential B₂ B₃
    J[B₁,B₂,B₃] (i + 1, j + 1) =
      (φ (i, j) - φ (i, j + 1)) * ψ (i, j) -
      (φ (i + 1, j) - φ (i + 1, j + 1)) * ψ (i + 1, j) +
      ((φ (i + 1, j) - φ (i, j)) * ψ (i + 1, j) -
      (φ (i + 1, j + 1) - φ (i, j + 1)) * ψ (i + 1, j + 1)) := by
  dsimp only
  let φ := phiPotential B₁ B₂
  let ψ := psiPotential B₂ B₃
  -- The two-step identity is first applied at the northeast and southwest corners.
  have hTwoZ := green_two_step_identity φ ψ (i + 1, j + 1) (i + 1, j + 1)
  have hTwoX := green_two_step_identity φ ψ (i + 1, j + 1) (i, j)
  have hφn := phiPotential_sub_eq_field B₁ B₂ hadd₁ hadd₂ (i, j) (i, j + 1)
  have hψe := psiPotential_sub_eq_field B₂ B₃ hadd₂ hadd₃ (i, j) (i + 1, j)
  have hφe := phiPotential_sub_eq_field B₁ B₂ hadd₁ hadd₂ (i, j + 1) (i + 1, j + 1)
  have hψn := psiPotential_sub_eq_field B₂ B₃ hadd₂ hadd₃ (i + 1, j) (i + 1, j + 1)
  have hφs : φ (i, j) - φ (i, j + 1) =
        B₂ (i, j) (i, j + 1) - B₁ (i, j) (i, j + 1) := by
    linarith [hφn]
  have hK : (φ (i, j) - φ (i, j + 1)) *
      (ψ (i + 1, j) - ψ (i, j)) =
      (B₂ (i, j) (i, j + 1) - B₁ (i, j) (i, j + 1)) *
        (B₂ (i, j) (i + 1, j) - B₃ (i, j) (i + 1, j)) := by
    rw [hφs, hψe]
  have hψs : ψ (i + 1, j) - ψ (i + 1, j + 1) =
      B₃ (i + 1, j) (i + 1, j + 1) - B₂ (i + 1, j) (i + 1, j + 1) := by
    linarith [hψn]
  have hJ :
      (φ (i + 1, j + 1) - φ (i, j + 1)) *
        (ψ (i + 1, j) - ψ (i + 1, j + 1)) = J[B₁,B₂,B₃] (i + 1, j + 1) := by
    rw [hφe, hψs]
    simp only [discreteJacobian, latticeEast, latticeNorth, Prod.mk_sub_mk,
      add_sub_cancel_right, sub_zero]
  -- The identified southwest factor vanishes by recovery, `eq:two-step`.
  have hcancel := recovery_cancellation ω B₁ B₂ B₃ hrec₁ hrec₂ hrec₃
    horder₁₂ horder₂₃ (i, j)
  simp only [latticeEast, latticeNorth, Prod.mk_add_mk, add_zero] at hcancel
  have hKzero :
      (φ (i, j) - φ (i, j + 1)) * (ψ (i + 1, j) - ψ (i, j)) = 0 := by
    rw [hK]
    exact hcancel
  -- Subtract the southwest identity from the northeast one to obtain `eq:square`.
  have hEdgeSum :
      (φ (i, j) - φ (i, j + 1)) * ψ (i, j) -
        (φ (i + 1, j) - φ (i + 1, j + 1)) * ψ (i + 1, j) +
        ((φ (i + 1, j) - φ (i, j)) * ψ (i + 1, j) -
          (φ (i + 1, j + 1) - φ (i, j + 1)) * ψ (i + 1, j + 1)) =
        (φ (i + 1, j + 1) - φ (i, j + 1)) *
            (ψ (i + 1, j) - ψ (i + 1, j + 1)) -
          (φ (i, j) - φ (i, j + 1)) * (ψ (i + 1, j) - ψ (i, j)) := by
    linear_combination -hTwoX + hTwoZ
  rw [hKzero, hJ] at hEdgeSum
  simpa only [φ, ψ, sub_zero] using hEdgeSum.symm

/-- *Geodesics with a common direction*, Lemma 5.1.

The sum of Jacobian determinants over a box equals the signed boundary circulation and is
bounded by the endpoint rectangle area (`eq:circ`, `eq:circ-bd`). -/
theorem Proof.discrete_green
    (ω : WeightEnvironment) (B₁ B₂ B₃ : LatticeField)
    (hadd₁ : isAdditive B₁) (hadd₂ : isAdditive B₂) (hadd₃ : isAdditive B₃)
    (hrec₁ : recoversEnvironment ω B₁)
    (hrec₂ : recoversEnvironment ω B₂)
    (hrec₃ : recoversEnvironment ω B₃)
    (horder₁₂ : cocycleSoutheastLE B₁ B₂)
    (horder₂₃ : cocycleSoutheastLE B₂ B₃) :
    ∀ n : ℕ, 0 < n →
      (jacobianBoxSum B₁ B₂ B₃ n =
        greenBoundaryTermMinus (phiPotential B₁ B₂) (psiPotential B₂ B₃) n -
        greenBoundaryTermPlus (phiPotential B₁ B₂) (psiPotential B₂ B₃) n) ∧
      (jacobianBoxSum B₁ B₂ B₃ n ≤
        greenRectangleArea (phiPotential B₁ B₂) (psiPotential B₂ B₃) n) := by
  intro n _hn
  let φ : ℕ → ℕ → ℝ := fun i j => phiPotential B₁ B₂ ((i : ℤ), (j : ℤ))
  let ψ : ℕ → ℕ → ℝ := fun i j => psiPotential B₂ B₃ ((i : ℤ), (j : ℤ))
  -- Sum the local identity; each interior edge cancels with its adjacent plaquette.
  have hbox : jacobianBoxSum B₁ B₂ B₃ n =
      greenBoundaryTermMinus (phiPotential B₁ B₂) (psiPotential B₂ B₃) n -
      greenBoundaryTermPlus (phiPotential B₁ B₂) (psiPotential B₂ B₃) n := by
    rw [green_boundary_minus_eq, green_boundary_plus_eq]
    unfold jacobianBoxSum
    simp_rw [green_plaquette ω B₁ B₂ B₃ hadd₁ hadd₂ hadd₃ hrec₁ hrec₂ hrec₃
      horder₁₂ horder₂₃]
    simpa only [φ, ψ, Nat.cast_zero, Nat.cast_add, Nat.cast_one] using
      green_box_telescope
        (fun i j => (φ i j - φ i (j + 1)) * ψ i j)
        (fun i j => (φ (i + 1) j - φ i j) * ψ (i + 1) j) n
  refine ⟨hbox, ?_⟩
  -- Southeast order gives the monotonicity used in the normalized boundary estimate.
  obtain ⟨hφe, hφs⟩ := potential_grid_order B₁ B₂ hadd₁ hadd₂ horder₁₂
  obtain ⟨hψe, hψs⟩ := potential_grid_order B₂ B₃ hadd₂ hadd₃ horder₂₃
  rw [hbox, green_boundary_minus_eq, green_boundary_plus_eq]
  simpa only [φ, ψ, phiPotential, psiPotential, greenRectangleArea,
    Nat.cast_zero, Nat.cast_add, Nat.cast_one] using
    green_boundary_bound φ ψ hφe hφs hψe hψs n

end LPP.NoThreeGeodesics
