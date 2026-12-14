/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Lower.Side.GridLine
public import LeanPool.FPPFluctuations.Lattice.PowPatch.Transversal
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
import LeanPool.FPPFluctuations.Lattice.Planar.Adjacency
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts

/-! Passing between an extended planar line and a strip walk (pl:1504). -/

public section

namespace FPPCurvature

open AhlbergHoffman.Planar CurvatureVariance FPPLattice SimpleGraph

/-- Integer coordinate pair of a vertex in the square-lattice model. -/
@[expose] def sideGrid (x : Vertex 1) : ℤ × ℤ := (x.1, x.2 0)

theorem side_grid_injective : Function.Injective sideGrid := by
  intro u v h
  apply Prod.ext
  · exact congrArg (fun w : ℤ × ℤ => w.1) h
  · funext j
    fin_cases j
    exact congrArg Prod.snd h

/-- Graph homomorphism from the vertex coordinates to the square lattice. -/
@[expose] def sideGridHom : latticeGraph 1 →g squareLattice where
  toFun := sideGrid
  map_rel' := by
    intro u v h
    exact squareLattice_adj.mpr ((latticeGraph_adj_iff u v).mp h)

theorem side_gridPoint_grid (x : Vertex 1) : powPatchGridPoint (sideGrid x) = point x := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · apply PiLp.ext
    intro j
    fin_cases j
    rfl

theorem side_grid_support_in_strip {n : ℕ} {j y : ℤ}
    (Q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y)) (hQ : IsStripWalk 0 n Q) :
    ∀ v ∈ (Q.map sideGridHom).support, 0 ≤ v.1 ∧ v.1 ≤ (n : ℤ) := by
  intro v hv
  rw [Walk.support_map] at hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  exact contact_support_inStrip Q hQ ⟨le_rfl, Int.natCast_nonneg n⟩ hw

theorem side_gridLine_at {n : ℕ} {j y : ℤ} (down : Bool)
    (Q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y)) (k : ℕ) (hk : k ≤ Q.length) :
    powPatchGridPoint (sideGridLine down (Q.map sideGridHom) (k : ℤ)) = point (Q.getVert k) := by
  let R : squareLattice.Walk (0, j) ((n : ℤ), y) := Q.map sideGridHom
  change powPatchGridPoint (sideGridLine down R (k : ℤ)) = point (Q.getVert k)
  have hR : R.length = Q.length := Walk.length_map sideGridHom Q
  rw [sideGridLine_at_index down R (k := k) (hR.symm ▸ hk)]
  change powPatchGridPoint ((Q.map sideGridHom).getVert k) = point (Q.getVert k)
  rw [Walk.getVert_map]
  exact side_gridPoint_grid _

/-- A lower strip walk to a point on the left of the extended line intersects the original route. -/
theorem side_lower_prefix_meets {n : ℕ} {j y : ℤ} (down : Bool)
    (Q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y)) (hpath : Q.IsPath) (hQ : IsStripWalk 0 n Q)
    {x : Vertex 1} (hleft : IsLeftOf (sideGridLine down (Q.map sideGridHom)) (sideGrid x)) :
    ∀ i < j, ∀ P : (latticeGraph 1).Walk (vtx 0 i) x, IsStripWalk 0 n P →
      ∃ w ∈ P.support, w ∈ Q.support := by
  let R : squareLattice.Walk (0, j) ((n : ℤ), y) := Q.map sideGridHom
  have hstrip := side_grid_support_in_strip Q hQ
  have hℓ := sideGridLine_isLine down R (hpath.map side_grid_injective) hstrip
  have hfin : ColumnFinite (sideGridLine down R) := fun b => (sideGridLine_coordinateFinite down R
    b).1
  intro i hi P hP
  by_contra! hdisj
  have hstart : ((0 : ℤ), i) ∉ R.support := by
    intro h
    change (0, i) ∈ (Q.map sideGridHom).support at h
    rw [Walk.support_map] at h
    obtain ⟨u, hu, he⟩ := List.mem_map.mp h
    have hu' : u = vtx 0 i := side_grid_injective he
    exact hdisj u (hu'.symm ▸ P.start_mem_support) hu
  have hright := sideGridLine_right_of_below down R (Int.natCast_nonneg n) hstrip hi hstart
  obtain ⟨w, hw, hwℓ⟩ := exists_mem_range_of_isLeftOf_of_isRightOf hℓ hfin hleft hright
    (P.map sideGridHom).reverse
  change w ∈ ((P.map sideGridHom).reverse).support at hw
  rw [Walk.support_reverse, List.mem_reverse, Walk.support_map] at hw
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
  have hust := contact_support_inStrip P hP ⟨le_rfl, Int.natCast_nonneg n⟩ hu
  have huR := (sideGridLine_mem_iff down R (v := sideGrid u) hust).mp hwℓ
  change sideGrid u ∈ (Q.map sideGridHom).support at huR
  rw [Walk.support_map] at huR
  obtain ⟨v, hv, he⟩ := List.mem_map.mp huR
  have hvu : v = u := side_grid_injective he
  exact hdisj u hu (hvu ▸ hv)

end FPPCurvature
