/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.Additive
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.FiniteEdgeStep
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LatticeEdgeIntegration
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Equality from ordered edges and equal means

Two additive random cocycles agree almost surely if their integrable edge increments are ordered
and have equal means. This gives the field identification used at differentiable directions in
Theorem A.1(k) of arXiv:1908.09040v3, supporting Theorem A.4(e).
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPP.Busemann

namespace LPP.GeodesicGeometry

/-- Almost-sure equality of two additive random cocycles follows from opposite
orders on east and north edges and equality of their integrable means at every
root and edge. The conclusion is only almost-sure equality of fields.
This measure-theoretic helper supplies the field agreement in
Theorem A.1(k) of arXiv:1908.09040v3 from the pointwise hypotheses here. -/
theorem ae_eq_of_opposite_edge_orders_same_means
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C D : Lattice → Lattice → Ω → ℝ)
    (hAddC : ∀ᵐ ω ∂P, isAdditive (fun x y => C x y ω))
    (hAddD : ∀ᵐ ω ∂P, isAdditive (fun x y => D x y ω))
    (hIntegrableC : ∀ (x : Lattice) (i : Fin 2),
      Integrable (fun ω => C x (x + finiteEdgeStep i) ω) P)
    (hIntegrableD : ∀ (x : Lattice) (i : Fin 2),
      Integrable (fun ω => D x (x + finiteEdgeStep i) ω) P)
    (hOrder : ∀ᵐ ω ∂P, ∀ x : Lattice,
      C x (x + ((1 : ℤ), (0 : ℤ))) ω ≤
          D x (x + ((1 : ℤ), (0 : ℤ))) ω ∧
        D x (x + ((0 : ℤ), (1 : ℤ))) ω ≤
          C x (x + ((0 : ℤ), (1 : ℤ))) ω)
    (hMean : ∀ (x : Lattice) (i : Fin 2),
      (∫ ω, C x (x + finiteEdgeStep i) ω ∂P) =
        ∫ ω, D x (x + finiteEdgeStep i) ω ∂P) :
    ∀ᵐ ω ∂P, ∀ x y : Lattice, C x y ω = D x y ω := by
  classical
  let east : Lattice := (1, 0)
  let north : Lattice := (0, 1)
  have hEastEq : ∀ᵐ ω ∂P, ∀ x : Lattice,
      C x (x + east) ω = D x (x + east) ω := by
    apply ae_all_iff.mpr
    intro x
    have hLe : (fun ω => C x (x + east) ω) ≤ᵐ[P]
        (fun ω => D x (x + east) ω) := by
      filter_upwards [hOrder] with ω hω
      exact (hω x).1
    have hIntC : Integrable (fun ω => C x (x + east) ω) P := by
      simpa [east, finiteEdgeStep] using hIntegrableC x (0 : Fin 2)
    have hIntD : Integrable (fun ω => D x (x + east) ω) P := by
      simpa [east, finiteEdgeStep] using hIntegrableD x (0 : Fin 2)
    have hMeanEast :
        (∫ ω, C x (x + east) ω ∂P) =
          ∫ ω, D x (x + east) ω ∂P := by
      simpa [east, finiteEdgeStep] using hMean x (0 : Fin 2)
    exact (integral_eq_iff_of_ae_le hIntC hIntD hLe).mp hMeanEast
  have hNorthEq : ∀ᵐ ω ∂P, ∀ x : Lattice,
      C x (x + north) ω = D x (x + north) ω := by
    apply ae_all_iff.mpr
    intro x
    have hLe : (fun ω => D x (x + north) ω) ≤ᵐ[P]
        (fun ω => C x (x + north) ω) := by
      filter_upwards [hOrder] with ω hω
      exact (hω x).2
    have hIntC : Integrable (fun ω => C x (x + north) ω) P := by
      simpa [north, finiteEdgeStep] using hIntegrableC x (1 : Fin 2)
    have hIntD : Integrable (fun ω => D x (x + north) ω) P := by
      simpa [north, finiteEdgeStep] using hIntegrableD x (1 : Fin 2)
    have hMeanNorth :
        (∫ ω, D x (x + north) ω ∂P) =
          ∫ ω, C x (x + north) ω ∂P := by
      simpa [north, finiteEdgeStep] using (hMean x (1 : Fin 2)).symm
    exact ((integral_eq_iff_of_ae_le hIntD hIntC hLe).mp hMeanNorth).symm
  filter_upwards [hEastEq, hNorthEq, hAddC, hAddD]
    with ω hEast hNorth hAddCω hAddDω
  let E : Lattice → Fin 2 → ℝ :=
    fun x i => C x (x + finiteEdgeStep i) ω
  have hCurl : ∀ x, E x 0 + E (x + (1, 0)) 1 =
      E x 1 + E (x + (0, 1)) 0 := by
    intro x
    have hEastSquare := hAddCω x (x + east) (x + (1, 1))
    have hNorthSquare := hAddCω x (x + north) (x + (1, 1))
    have hEastStep : (x + east) + north = x + (1, 1) := by
      ext <;> simp [east, north, Prod.mk_add_mk, add_assoc]
    have hNorthStep : (x + north) + east = x + (1, 1) := by
      ext <;> simp [east, north, Prod.mk_add_mk, add_assoc]
    dsimp [E, finiteEdgeStep]
    rw [hEastStep, hNorthStep]
    linarith only [hEastSquare, hNorthSquare]
  obtain ⟨F, _, _, _, hUnique⟩ := exists_unique_lattice_edge_extension E hCurl
  have hCEdges (x : Lattice) :
      C x (x + (1, 0)) ω = E x 0 ∧
      C x (x + (0, 1)) ω = E x 1 := by
    constructor <;> simp [E, finiteEdgeStep]
  have hDEdges (x : Lattice) :
      D x (x + (1, 0)) ω = E x 0 ∧
      D x (x + (0, 1)) ω = E x 1 := by
    constructor
    · simpa [E, finiteEdgeStep] using (hEast x).symm
    · simpa [E, finiteEdgeStep] using (hNorth x).symm
  have hCF : (fun x y => C x y ω) = F := hUnique _ hAddCω hCEdges
  have hDF : (fun x y => D x y ω) = F := hUnique _ hAddDω hDEdges
  have hCD := hCF.trans hDF.symm
  intro x y
  exact congrFun (congrFun hCD x) y

end LPP.GeodesicGeometry
