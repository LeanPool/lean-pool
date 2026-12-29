/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.RecoveringCocycle
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeEast
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeNorth
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.StepVector
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LatticeEdgeIntegration
import Mathlib.Tactic

/-!
# Local identities for recovering cocycles

Positive parts of diagonal increments determine outgoing edges, and the later edges determine
each diagonal increment. These identities prove the local recursion in Lemma 7.1 of *Geodesics
with a common direction in the planar corner growth model*.
-/

public section

open LPPDifferentiability LPP.Busemann
open scoped LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/--
Recovery and additivity express the two outgoing increments by positive parts of the diagonal
increment (`eq:F-inc`).
-/
theorem recovering_cocycle_outgoing_positive_parts
    (ω : WeightEnvironment) (B : RecoveringCocycle ω) (x : Lattice) :
    (B.val x (x + e₁) = ω x + max (-B.val (x + e₁) (x + e₂)) 0) ∧
    (B.val x (x + e₂) = ω x + max (B.val (x + e₁) (x + e₂)) 0) := by
  let east := B.val x (x + e₁)
  let north := B.val x (x + e₂)
  let diagonal := B.val (x + e₁) (x + e₂)
  have hAdd := B.property.1 x (x + e₁) (x + e₂)
  change east + diagonal = north at hAdd
  have hRecover := B.property.2 x
  change min east north = ω x at hRecover
  -- Translate recovery to the minimum of the east increment and its diagonal shift.
  have hMin : east + min 0 diagonal = ω x := by
    rw [← min_add_add_left, add_zero, hAdd]
    exact hRecover
  constructor
  · rcases le_total diagonal 0 with hNonpos | hNonneg
    · have hRecover' : east + diagonal = ω x := by
        simpa only [min_eq_right hNonpos] using hMin
      change east = ω x + max (-diagonal) 0
      rw [max_eq_left (neg_nonneg.mpr hNonpos)]
      linarith only [hRecover']
    · have hRecover' : east = ω x := by
        simpa only [min_eq_left hNonneg, add_zero] using hMin
      change east = ω x + max (-diagonal) 0
      rw [max_eq_right (neg_nonpos.mpr hNonneg)]
      simpa only [add_zero] using hRecover'
  · rcases le_total diagonal 0 with hNonpos | hNonneg
    · have hRecover' : east + diagonal = ω x := by
        simpa only [min_eq_right hNonpos] using hMin
      have hNorth : north = ω x := by
        linarith only [hAdd, hRecover']
      change north = ω x + max diagonal 0
      rw [max_eq_right hNonpos]
      simpa only [add_zero] using hNorth
    · have hRecover' : east = ω x := by
        simpa only [min_eq_left hNonneg, add_zero] using hMin
      have hNorth : north = ω x + diagonal := by
        linarith only [hAdd, hRecover']
      change north = ω x + max diagonal 0
      rw [max_eq_left hNonneg]
      exact hNorth

/--
The diagonal increment at a site is determined by the two later outgoing increments (Lemma
7.1(a), `eq:rec`).
-/
theorem recovering_cocycle_diagonal_recursion
    (ω : WeightEnvironment) (B : RecoveringCocycle ω) (x : Lattice) :
    B.val (x + e₁) (x + e₂) =
      ω (x + e₁) - ω (x + e₂) +
        max (B.val (x + e₁ + e₁) (x + e₁ + e₂)) 0 -
        max (-B.val (x + e₁ + e₂) (x + e₂ + e₂)) 0 := by
  -- Additivity compares the two increments to their common northeast successor.
  have hCommon := B.property.1 (x + e₁) (x + e₂) (x + e₁ + e₂)
  have hNorth :=
    (recovering_cocycle_outgoing_positive_parts ω B (x + e₁)).2
  have hEast :=
    (recovering_cocycle_outgoing_positive_parts ω B (x + e₂)).1
  have hSwitch : (x + e₂) + e₁ = (x + e₁) + e₂ := by
    ext <;> simp [latticeEast, latticeNorth, add_comm, add_left_comm, add_assoc]
  rw [hSwitch] at hEast
  change B.val (x + e₁) (x + e₂) +
      B.val (x + e₂) (x + e₁ + e₂) =
    B.val (x + e₁) (x + e₁ + e₂) at hCommon
  change B.val (x + e₁) (x + e₁ + e₂) =
      ω (x + e₁) + max (B.val (x + e₁ + e₁) (x + e₁ + e₂)) 0 at hNorth
  change B.val (x + e₂) (x + e₁ + e₂) =
      ω (x + e₂) + max (-B.val (x + e₁ + e₂) (x + e₂ + e₂)) 0 at hEast
  linarith only [hCommon, hNorth, hEast]

/--
Additive fields agreeing on every outgoing unit edge agree at every pair of signed lattice sites
(Lemma 7.1(b), Theorem 3.5(g)).
-/
theorem additiveField_eq_of_edges_eq
    (B C : LatticeField) (hAddB : isAdditive B) (hAddC : isAdditive C)
    (hEdges : ∀ x : Lattice, ∀ east : Bool,
      B x (x + stepVector east) = C x (x + stepVector east)) :
    B = C := by
  -- Integrate the shared edge field; additivity makes its extension unique.
  let E : Lattice → Fin 2 → ℝ := fun x i =>
    if i = 0 then B x (x + (1, 0)) else B x (x + (0, 1))
  have hCurl : ∀ x, E x 0 + E (x + (1, 0)) 1 =
      E x 1 + E (x + (0, 1)) 0 := by
    intro x
    have hEast := hAddB x (x + (1, 0)) (x + (1, 1))
    have hNorth := hAddB x (x + (0, 1)) (x + (1, 1))
    simpa [E, add_comm, add_left_comm, add_assoc] using
      (show B x (x + (1, 0)) + B (x + (1, 0)) (x + (1, 1)) =
          B x (x + (0, 1)) + B (x + (0, 1)) (x + (1, 1)) by
        linarith only [hEast, hNorth])
  have hBEdges : ∀ x, B x (x + (1, 0)) = E x 0 ∧
      B x (x + (0, 1)) = E x 1 := by
    intro x
    constructor <;> simp [E]
  have hCEdges : ∀ x, C x (x + (1, 0)) = E x 0 ∧
      C x (x + (0, 1)) = E x 1 := by
    intro x
    constructor
    · have h := (hEdges x true).symm
      simpa [E, stepVector, latticeEast] using h
    · have h := (hEdges x false).symm
      simpa [E, stepVector, latticeNorth] using h
  obtain ⟨F, _, _, _, hUnique⟩ :=
    LPPDifferentiability.exists_unique_lattice_edge_extension E hCurl
  have hB : B = F := hUnique B hAddB hBEdges
  have hC : C = F := hUnique C hAddC hCEdges
  exact hB.trans hC.symm

end LPP.NoThreeGeodesics
