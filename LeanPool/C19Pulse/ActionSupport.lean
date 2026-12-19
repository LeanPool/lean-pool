/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanDarkEnergyDerivation. -/
module

public import LeanPool.C19Pulse.Fields
public import Mathlib.Data.ZMod.Basic

/-! # Directed action and reversal in the original pulse coordinates -/

@[expose] public section

namespace C19Pulse.V37Substrate
noncomputable section
variable {S : Type}

/-- Site velocities for the two complex vector fields. -/
structure Velocity (Site : Type) where
  /-- Velocity of the matter profile at each site. -/
  psiDot : Site → C3
  /-- Velocity of the substrate profile at each site. -/
  chiDot : Site → C3

/-- Exterior product ordered by the three increasing coordinate pairs. -/
def wedge (u v : C3) : C3
  | 0 => u 0 * v 1 - u 1 * v 0
  | 1 => u 0 * v 2 - u 2 * v 0
  | _ => u 1 * v 2 - u 2 * v 1

/-- An oriented bond indexed by its source and neighbor direction. -/
abbrev C19Edge (Site : Type) := Site × C19Neighbor

/-- A cubic site with all coordinates reduced modulo the period. -/
abbrev PeriodicCubicSite (L : ℕ) := Fin 3 → ZMod L

/-- Periodic translation by one directed stencil offset. -/
def periodicC19Neighbor (L : ℕ) (site : PeriodicCubicSite L)
    (neighbor : C19Neighbor) : PeriodicCubicSite L :=
  fun axis => site axis + (c19Coord axis neighbor : ℤ)

theorem periodic_c19_neighbor_reverse (L : ℕ)
    (site : PeriodicCubicSite L) (neighbor : C19Neighbor) :
    periodicC19Neighbor L (periodicC19Neighbor L site neighbor)
      (c19Reverse neighbor) = site := by
  funext axis
  simp [periodicC19Neighbor, c19_reverse_coord]

/-- Periodic lattice equipped with the C19 bond reversal. -/
def periodicC19Geometry (L : ℕ) : C19Lattice (PeriodicCubicSite L) where
  neighbor := periodicC19Neighbor L
  neighbor_reverse := periodic_c19_neighbor_reverse L

/-- Sum of the two kinetic energies with unit kinetic normalization. -/
def kinetic [Fintype S] (v : Velocity S) : ℝ :=
  (∑ i, density (v.psiDot i)) / 2 + 1 * (∑ i, density (v.chiDot i)) / 2

/-- Flat sixth-power well evaluated at the chi density. -/
def radialWell (y : ℝ) : ℝ :=
  (y - chi0 ^ 2) ^ 6 / (4 * chi0 ^ 8)

/-- Local well and coupling energy plus directed area and spring terms. -/
def potential [Fintype S] (g : C19Lattice S) (q : State S) : ℝ :=
  (∑ i, (radialWell (density (q.chi i)) +
    density (q.chi i) * density (q.psi i) / 2 + density (q.psi i) ^ 2 / 4)) +
  (∑ e : C19Edge S, c19Weight e.2 / (2 * chi0 ^ 2) * density
    (difference (wedge (q.chi e.1) (q.psi e.1))
      (wedge (q.chi (g.neighbor e.1 e.2)) (q.psi (g.neighbor e.1 e.2))))) +
  ∑ e : C19Edge S, c19Weight e.2 / 2 * density
    (difference (q.chi e.1) (q.chi (g.neighbor e.1 e.2)))

/-- Kinetic energy less the complete potential on the finite lattice. -/
def action [Fintype S] (g : C19Lattice S) (q : State S) (v : Velocity S) : ℝ :=
  kinetic v - potential g q

end
end C19Pulse.V37Substrate

namespace C19Pulse.GeometryAudit
noncomputable section
open C19Pulse.V37Substrate

theorem c19_reverse_involution (neighbor : C19Neighbor) :
    c19Reverse (c19Reverse neighbor) = neighbor := by
  fin_cases neighbor <;> rfl

theorem c19_reverse_weight (neighbor : C19Neighbor) :
    c19Weight (c19Reverse neighbor) = c19Weight neighbor := by
  fin_cases neighbor <;> rfl

theorem face_neighbor_weight (neighbor : C19Neighbor)
    (h : neighbor.val < 6) : c19Weight neighbor = 2 := by
  simp [c19Weight, h]

end
end C19Pulse.GeometryAudit

namespace C19Pulse.EnergyTransfer
noncomputable section
open C19Pulse.V37Substrate
open C19Pulse.GeometryAudit

/-- Exchange the bond endpoints and reverse the direction. -/
def reverseEdge {Site : Type} (geometry : C19Lattice Site)
    (edge : C19Edge Site) : C19Edge Site :=
  (geometry.neighbor edge.1 edge.2, c19Reverse edge.2)

theorem reverse_edge_involution {Site : Type} (geometry : C19Lattice Site)
    (edge : C19Edge Site) : reverseEdge geometry (reverseEdge geometry edge) = edge := by
  rcases edge with ⟨site, direction⟩
  simp [reverseEdge, geometry.neighbor_reverse, c19_reverse_involution]

/-- Permutation of directed bonds induced by reversal. -/
def reverseEdgeEquiv {Site : Type} (geometry : C19Lattice Site) :
    C19Edge Site ≃ C19Edge Site where
  toFun := reverseEdge geometry
  invFun := reverseEdge geometry
  left_inv := reverse_edge_involution geometry
  right_inv := reverse_edge_involution geometry

end
end C19Pulse.EnergyTransfer

namespace C19Pulse.BlochCarrierReduction
noncomputable section
open C19Pulse.V37Substrate

/-- Signed coordinate permutation identifying areas with cross products. -/
def hodgeArea (a : C3) : C3
  | 0 => a 2
  | 1 => -a 1
  | _ => a 0

/-- Uniform axial chi vector of the specified radius. -/
def axisChi (radius : ℝ) : C3
  | 0 => radius
  | _ => 0

/-- Transverse matter vector with the prescribed amplitude and phase. -/
def transversePsi (amplitude : ℝ) (phase : ℂ) : C3
  | 1 => amplitude * phase
  | _ => 0

/-- Axial background with a site-dependent phase on the transverse mode. -/
def carrierState {Site : Type} (phase : Site → ℂ)
    (amplitude radius : ℝ) : State Site where
  psi site := transversePsi amplitude (phase site)
  chi _ := axisChi radius

end
end C19Pulse.BlochCarrierReduction
