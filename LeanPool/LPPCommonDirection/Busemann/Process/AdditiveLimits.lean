/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.Additive
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.FiniteEdgeStep
public import Mathlib.Topology.Instances.Real.Lemmas
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LatticeEdgeIntegration
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic

/-!
# Limits of additive lattice fields

Convergence on all unit edges implies convergence between every pair of lattice sites. This is
the deterministic extension used to identify Busemann limits from their edge increments.
-/

@[expose] public section

open Filter LPPDifferentiability
open scoped BigOperators Topology

namespace LPP.Busemann

private theorem additive_eq_signed_edge_sums_local
    (F : Lattice → Lattice → ℝ) (hF : isAdditive F) (x y : Lattice) :
    F x y =
      (if x.1 ≤ y.1 then
        ∑ k ∈ Finset.Ico x.1 y.1, F (k, x.2) ((k, x.2) + finiteEdgeStep 0)
       else
        -(∑ k ∈ Finset.Ico y.1 x.1,
          F (k, x.2) ((k, x.2) + finiteEdgeStep 0))) +
      (if x.2 ≤ y.2 then
        ∑ k ∈ Finset.Ico x.2 y.2, F (y.1, k) ((y.1, k) + finiteEdgeStep 1)
       else
        -(∑ k ∈ Finset.Ico y.2 x.2,
          F (y.1, k) ((y.1, k) + finiteEdgeStep 1))) := by
  classical
  let E : Lattice → Fin 2 → ℝ := fun z i => F z (z + finiteEdgeStep i)
  have hCurl (z : Lattice) :
      E z 0 + E (z + (1, 0)) 1 = E z 1 + E (z + (0, 1)) 0 := by
    dsimp [E, finiteEdgeStep]
    have hz₀ : z + (1, 0) + (0, 1) = z + (1, 1) := by
      ext <;> simp [Prod.mk_add_mk, add_assoc]
    have hz₁ : z + (0, 1) + (1, 0) = z + (1, 1) := by
      ext <;> simp [Prod.mk_add_mk, add_assoc]
    rw [hz₀, hz₁]
    exact (hF z (z + (1, 0)) (z + (1, 1))).trans
      (hF z (z + (0, 1)) (z + (1, 1))).symm
  obtain ⟨G, hGadd, hGedge, hGformula, hUnique⟩ :=
    exists_unique_lattice_edge_extension E hCurl
  have hFE (z : Lattice) :
      F z (z + (1, 0)) = E z 0 ∧ F z (z + (0, 1)) = E z 1 := by
    dsimp [E, finiteEdgeStep]
    exact ⟨rfl, rfl⟩
  have hFG : F = G := hUnique F hF hFE
  have hFormula := hGformula x y
  rw [← hFG] at hFormula
  simpa [E, finiteEdgeStep] using hFormula

/-- If additive real-valued lattice fields have convergent values on all
horizontal and vertical unit edges, then their values between any signed pair
of sites converge. This is the limit step used to identify Busemann limits
from their unit-edge limits. -/
theorem tendsto_additive_pair_of_edge_tendsto
    (F : ℕ → Lattice → Lattice → ℝ)
    (G : Lattice → Lattice → ℝ)
    (hF : ∀ n, isAdditive (F n))
    (hG : isAdditive G)
    (hEdges : ∀ z i, Tendsto
      (fun n => F n z (z + finiteEdgeStep i)) atTop
      (𝓝 (G z (z + finiteEdgeStep i))))
    (x y : Lattice) :
    Tendsto (fun n => F n x y) atTop (𝓝 (G x y)) := by
  classical
  have hHorizontal : Tendsto
      (fun n => if x.1 ≤ y.1 then
        ∑ k ∈ Finset.Ico x.1 y.1,
          F n (k, x.2) ((k, x.2) + finiteEdgeStep 0)
       else -(∑ k ∈ Finset.Ico y.1 x.1,
          F n (k, x.2) ((k, x.2) + finiteEdgeStep 0))) atTop
      (𝓝 (if x.1 ≤ y.1 then
        ∑ k ∈ Finset.Ico x.1 y.1,
          G (k, x.2) ((k, x.2) + finiteEdgeStep 0)
       else -(∑ k ∈ Finset.Ico y.1 x.1,
          G (k, x.2) ((k, x.2) + finiteEdgeStep 0)))) := by
    by_cases hxy : x.1 ≤ y.1
    · simpa [hxy] using tendsto_finsetSum _
        (fun k _ => hEdges (k, x.2) 0)
    · simpa [hxy] using (tendsto_finsetSum _
        (fun k _ => hEdges (k, x.2) 0)).neg
  have hVertical : Tendsto
      (fun n => if x.2 ≤ y.2 then
        ∑ k ∈ Finset.Ico x.2 y.2,
          F n (y.1, k) ((y.1, k) + finiteEdgeStep 1)
       else -(∑ k ∈ Finset.Ico y.2 x.2,
          F n (y.1, k) ((y.1, k) + finiteEdgeStep 1))) atTop
      (𝓝 (if x.2 ≤ y.2 then
        ∑ k ∈ Finset.Ico x.2 y.2,
          G (y.1, k) ((y.1, k) + finiteEdgeStep 1)
       else -(∑ k ∈ Finset.Ico y.2 x.2,
          G (y.1, k) ((y.1, k) + finiteEdgeStep 1)))) := by
    by_cases hxy : x.2 ≤ y.2
    · simpa [hxy] using tendsto_finsetSum _
        (fun k _ => hEdges (y.1, k) 1)
    · simpa [hxy] using (tendsto_finsetSum _
        (fun k _ => hEdges (y.1, k) 1)).neg
  have hSum := hHorizontal.add hVertical
  convert hSum using 1
  · ext n
    exact additive_eq_signed_edge_sums_local (F n) (hF n) x y
  · rw [additive_eq_signed_edge_sums_local G hG x y]

end LPP.Busemann

end
