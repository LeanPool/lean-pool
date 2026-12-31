/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

public import LeanPool.FPPLimitShape.AhlbergHoffman.Bridge.IsoWalk
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsGeodesic
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime

/-!
# The grid as the two-dimensional lattice of FPP-variance

The main statements work on `ℤ × ℤ` with `AhlbergHoffman.grid`; the FPP-variance library works
on `Vertex 1 = ℤ × (Fin 1 → ℤ)` with `latticeGraph 1`. This file transports vertices, edges,
configurations, walks, costs and passage times between the two.

* `AhlbergHoffman.Bridge.toVertex`, `AhlbergHoffman.Bridge.gridIso`
* `AhlbergHoffman.Bridge.edgeEquiv`, `AhlbergHoffman.Bridge.configEquiv`
* `AhlbergHoffman.Bridge.walkEquiv`, `AhlbergHoffman.Bridge.walkCost_walkEquiv`
* `AhlbergHoffman.Bridge.passageTime_eq`, `AhlbergHoffman.Bridge.isGeodesic_walkEquiv`
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace AhlbergHoffman.Bridge

/-- The coordinate equivalence `ℤ × ℤ ≃ ℤ × (Fin 1 → ℤ)`. -/
def toVertex : ℤ × ℤ ≃ CurvatureVariance.Vertex 1 where
  toFun x := (x.1, fun _ => x.2)
  invFun v := (v.1, v.2 0)
  left_inv _ := rfl
  right_inv v := by
    ext
    · rfl
    · simp [Subsingleton.elim _ (0 : Fin 1)]

/-- `toVertex` is a graph isomorphism from the grid to the two-dimensional lattice graph. -/
def gridIso : grid ≃g CurvatureVariance.latticeGraph 1 where
  toEquiv := toVertex
  map_rel_iff' := by
    intro a b
    simp only [grid, CurvatureVariance.latticeGraph, SimpleGraph.fromRel_adj]
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp [toVertex, Prod.ext_iff, funext_iff, Fin.exists_fin_one, Fin.forall_fin_one,
      Pi.single_apply]

theorem gridIso_apply (x : ℤ × ℤ) : gridIso x = toVertex x := rfl

/-- The induced equivalence of edge sets. -/
def edgeEquiv : Edge ≃ CurvatureVariance.Edge 1 := gridIso.mapEdgeSet

theorem coe_edgeEquiv (e : Edge) :
    ((edgeEquiv e : CurvatureVariance.Edge 1) : Sym2 (CurvatureVariance.Vertex 1)) =
      Sym2.map toVertex e.val := rfl

/-- The measurable equivalence of configurations, `ω ↦ ω ∘ edgeEquiv.symm`. -/
def configEquiv : Config ≃ᵐ CurvatureVariance.Config 1 :=
  MeasurableEquiv.piCongrLeft (fun _ : CurvatureVariance.Edge 1 ↦ ℝ≥0) edgeEquiv

theorem configEquiv_apply (ω : Config) (e : CurvatureVariance.Edge 1) :
    configEquiv ω e = ω (edgeEquiv.symm e) := by
  rw [configEquiv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  simp

theorem configEquiv_edgeEquiv (ω : Config) (e : Edge) : configEquiv ω (edgeEquiv e) = ω e := by
  rw [configEquiv_apply, Equiv.symm_apply_apply]

/-- Walks of the grid and of the two-dimensional lattice correspond. -/
def walkEquiv (u v : ℤ × ℤ) :
    grid.Walk u v ≃ (CurvatureVariance.latticeGraph 1).Walk (toVertex u) (toVertex v) :=
  walkEquivOfIso gridIso u v

theorem length_walkEquiv {u v : ℤ × ℤ} (p : grid.Walk u v) :
    (walkEquiv u v p).length = p.length := length_walkEquivOfIso gridIso p

theorem support_walkEquiv {u v : ℤ × ℤ} (p : grid.Walk u v) :
    (walkEquiv u v p).support = p.support.map toVertex := support_walkEquivOfIso gridIso p

theorem isPath_walkEquiv {u v : ℤ × ℤ} (p : grid.Walk u v) :
    (walkEquiv u v p).IsPath ↔ p.IsPath := isPath_walkEquivOfIso gridIso p

theorem walkCost_walkEquiv (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    CurvatureVariance.walkCost (configEquiv ω) (walkEquiv u v p) = walkCost ω p :=
  dartWeightSum_map gridIso (ωG := ω) (ωH := configEquiv ω) (configEquiv_edgeEquiv ω) p

theorem passageTime_eq (ω : Config) (u v : ℤ × ℤ) :
    passageTime ω u v =
      CurvatureVariance.passageTime (configEquiv ω) (toVertex u) (toVertex v) :=
  iInf_dartWeightSum_map gridIso (ωG := ω) (ωH := configEquiv ω) (configEquiv_edgeEquiv ω) u v

theorem isGeodesic_walkEquiv {u v : ℤ × ℤ} (ω : Config) (p : grid.Walk u v) :
    IsGeodesic ω p ↔ CurvatureVariance.walkCost (configEquiv ω) (walkEquiv u v p) =
      CurvatureVariance.passageTime (configEquiv ω) (toVertex u) (toVertex v) := by
  rw [walkCost_walkEquiv, ← passageTime_eq]
  rfl

end AhlbergHoffman.Bridge
