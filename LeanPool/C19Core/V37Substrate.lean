/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

/-! Native V3.7 starting action for the static weak-field derivation.
The sums use directed C19 incidences, including both ends of each physical bond.
The native field and cubical definitions retain the conventions of the checked
research action. This module uses only Lean and Mathlib.

The offsets, reverse-direction identity, and periodic geometry originate in
G. D. Partin's earlier [Dirac geometry formalization][dirac-geometry].

[dirac-geometry]: https://github.com/gpartin/LeanDiracDerivation/blob/9eaf90dfb7cb59f69c519f58d79038bc1b1a5da8/LeanDirac/C19Geometry.lean#L21-L125
-/

@[expose] public section

namespace LeanEinstein.V37Substrate
noncomputable section
open BigOperators

/-- Triplet of complex native field components. -/
abbrev C3 := Fin 3 → ℂ

/-- Reference χ magnitude in the V3.7 normalization. -/
def chi0 : ℝ := 19
/-- Normalization constant κ of the V3.7 substrate. -/
def kappa : ℝ := 19

/-- Values of the Ψ and χ triplets at every site. -/
structure State (Site : Type) where
  /-- Matter triplet at each site. -/
  psi : Site → C3
  /-- Substrate triplet at each site. -/
  chi : Site → C3

/-- Time derivatives of the two native triplet fields. -/
structure Velocity (Site : Type) where
  /-- Time derivative of Ψ at each site. -/
  psiDot : Site → C3
  /-- Time derivative of χ at each site. -/
  chiDot : Site → C3

/-- Sum of the squared complex magnitudes of a triplet. -/
def density (v : C3) : ℝ :=
  ∑ component, Complex.normSq (v component)

/-- Componentwise second triplet minus first triplet. -/
def difference (u v : C3) : C3 :=
  fun component => v component - u component

/-- The three alternating pairwise minors of two complex triplets. -/
def wedge (u v : C3) : C3
  | 0 => u 0 * v 1 - u 1 * v 0
  | 1 => u 0 * v 2 - u 2 * v 0
  | _ => u 1 * v 2 - u 2 * v 1

/-- Index of one of the eighteen noncentral C19 directions. -/
abbrev C19Neighbor := Fin 18

/-- Signed integer displacement along an axis for a C19 direction. -/
def c19Coord (axis : Fin 3) (neighbor : C19Neighbor) : ℤ :=
  match neighbor.val, axis.val with
  | 0, 0 => 1 | 1, 0 => -1 | 2, 1 => 1 | 3, 1 => -1
  | 4, 2 => 1 | 5, 2 => -1
  | 6, 0 => -1 | 6, 1 => -1
  | 7, 0 => -1 | 7, 1 => 1
  | 8, 0 => 1 | 8, 1 => -1
  | 9, 0 => 1 | 9, 1 => 1
  | 10, 0 => -1 | 10, 2 => -1
  | 11, 0 => -1 | 11, 2 => 1
  | 12, 0 => 1 | 12, 2 => -1
  | 13, 0 => 1 | 13, 2 => 1
  | 14, 1 => -1 | 14, 2 => -1
  | 15, 1 => -1 | 15, 2 => 1
  | 16, 1 => 1 | 16, 2 => -1
  | 17, 1 => 1 | 17, 2 => 1
  | _, _ => 0

/-- Weight of a C19 direction, two for faces and one for edges. -/
def c19Weight (neighbor : C19Neighbor) : ℝ :=
  if neighbor.val < 6 then 2 else 1

/-- Index of the oppositely oriented C19 direction. -/
def c19Reverse (neighbor : C19Neighbor) : C19Neighbor :=
  ⟨match neighbor.val with
    | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4
    | 6 => 9 | 7 => 8 | 8 => 7 | 9 => 6
    | 10 => 13 | 11 => 12 | 12 => 11 | 13 => 10
    | 14 => 17 | 15 => 16 | 16 => 15 | _ => 14,
    by
      have h := neighbor.isLt
      interval_cases neighbor.val <;> decide⟩

theorem c19_reverse_coord (axis : Fin 3) (neighbor : C19Neighbor) :
    c19Coord axis (c19Reverse neighbor) = -c19Coord axis neighbor := by
  fin_cases axis <;> fin_cases neighbor <;> rfl

/-- Neighbor map with the reverse-direction law for each site and bond. -/
structure C19Lattice (Site : Type) where
  /-- Site reached by following the specified directed bond. -/
  neighbor : Site → C19Neighbor → Site
  neighbor_reverse : ∀ site direction,
    neighbor (neighbor site direction) (c19Reverse direction) = site

/-- Pair consisting of a starting site and a C19 direction. -/
abbrev C19Edge (Site : Type) := Site × C19Neighbor

/-- Cubic lattice coordinates taken modulo the box size. -/
abbrev PeriodicCubicSite (L : ℕ) := Fin 3 → ZMod L

/-- Neighbor obtained by adding the C19 offset in periodic coordinates. -/
def periodicC19Neighbor (L : ℕ) (site : PeriodicCubicSite L)
    (neighbor : C19Neighbor) : PeriodicCubicSite L :=
  fun axis => site axis + (c19Coord axis neighbor : ℤ)

theorem periodic_c19_neighbor_reverse (L : ℕ)
    (site : PeriodicCubicSite L) (neighbor : C19Neighbor) :
    periodicC19Neighbor L (periodicC19Neighbor L site neighbor)
      (c19Reverse neighbor) = site := by
  funext axis
  simp [periodicC19Neighbor, c19_reverse_coord]

/-- Reciprocal C19 geometry of a periodic cubic box. -/
def periodicC19Geometry (L : ℕ) : C19Lattice (PeriodicCubicSite L) where
  neighbor := periodicC19Neighbor L
  neighbor_reverse := periodic_c19_neighbor_reverse L

/-- Sum of the quadratic kinetic energies of the two triplet fields. -/
def kinetic [Fintype S] (v : Velocity S) : ℝ :=
  (∑ i, density (v.psiDot i)) / 2 + 1 * (∑ i, density (v.chiDot i)) / 2

/-- Sixth power of the displacement in squared χ magnitude, with the V3.7 normalization. -/
def radialWell (y : ℝ) : ℝ := (y - chi0^2)^6 / (4 * chi0^8)

/-- Full V3.7 potential summed over sites and directed C19 bonds. -/
def potential [Fintype S] (g : C19Lattice S) (q : State S) : ℝ :=
  (∑ i, (radialWell (density (q.chi i)) +
    density (q.chi i) * density (q.psi i) / 2 + density (q.psi i)^2 / 4)) +
  (∑ e : C19Edge S, c19Weight e.2 / (2 * chi0^2) * density
    (difference (wedge (q.chi e.1) (q.psi e.1))
      (wedge (q.chi (g.neighbor e.1 e.2)) (q.psi (g.neighbor e.1 e.2))))) +
  ∑ e : C19Edge S, c19Weight e.2 / 2 * density
    (difference (q.chi e.1) (q.chi (g.neighbor e.1 e.2)))

/-- Kinetic energy minus the V3.7 position energy. -/
def action [Fintype S] (g : C19Lattice S) (q : State S) (v : Velocity S) : ℝ :=
  kinetic v - potential g q

end
end LeanEinstein.V37Substrate
