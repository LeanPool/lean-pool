/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.GlobalPhaseNoether.BondCurrent

/-! Momentum balance identities from antisymmetric bond currents. -/

@[expose] public section

namespace LeanNoether

open BigOperators
open LeanDirac
noncomputable section

variable {Site : Type} [Fintype Site]

/-! First-moment identities for the directed C19 bond current. -/

/-- The stencil offset in one coordinate direction. -/
def edgeDisplacement (axis : Fin 3) (neighbor : C19Neighbor) : ℝ :=
  c19Coord axis neighbor

/-- The first moment of the directed bond current along one stencil axis. -/
def bondMoment (axis : Fin 3) (geometry : C19Lattice Site)
    (state : State Site) : ℝ :=
  ∑ edge : C19Edge Site,
    edgeDisplacement axis edge.2 * c19BondCurrent geometry state edge

theorem edgeDisplacement_reverse (axis : Fin 3) (neighbor : C19Neighbor) :
    edgeDisplacement axis (c19Reverse neighbor) = -edgeDisplacement axis neighbor := by
  simp only [edgeDisplacement, c19_reverse_coord, Int.cast_neg]

omit [Fintype Site] in
theorem bondMoment_pair_double (axis : Fin 3) (geometry : C19Lattice Site)
    (state : State Site) (edge : C19Edge Site) :
    edgeDisplacement axis edge.2 * c19BondCurrent geometry state edge +
      edgeDisplacement axis (c19Reverse edge.2) *
        c19BondCurrent geometry state (reverseC19Edge geometry edge) =
      2 * (edgeDisplacement axis edge.2 *
        c19BondCurrent geometry state edge) := by
  rw [edgeDisplacement_reverse, c19BondCurrent_reverse]
  ring

/-- The weighted sum of the C19 stencil offsets projected onto one coordinate axis. -/
def weightedOffsetSum (axis : Fin 3) : ℝ :=
  ∑ n : C19Neighbor, c19Weight n * (c19Coord axis n : ℝ)

/-- The entry of the stencil's weighted second moment for the two given axes. -/
def weightedSecondMoment (axis axis' : Fin 3) : ℝ :=
  ∑ n : C19Neighbor,
    c19Weight n * (c19Coord axis n : ℝ) * (c19Coord axis' n : ℝ)

theorem weighted_second_moment_symmetric (axis axis' : Fin 3) :
    weightedSecondMoment axis axis' = weightedSecondMoment axis' axis := by
  unfold weightedSecondMoment
  apply Finset.sum_congr rfl
  intro n hn
  ring

/-- The charge-weighted position moment normalized by the supplied `total`. -/
def centerOfMassCoordinate (charge : Site → ℝ)
    (position : Site → ℝ) (total : ℝ) : ℝ :=
  (∑ site, position site * charge site) / total

theorem centerOfMassCoordinate_zero_charge
    (charge : Site → ℝ) (position : Site → ℝ) (total : ℝ)
    (hzero : ∀ site, charge site = 0) :
    centerOfMassCoordinate charge position total = 0 := by
  unfold centerOfMassCoordinate
  simp [hzero]

theorem centerOfMassCoordinate_scale
    (charge : Site → ℝ) (position : Site → ℝ) (total scale : ℝ)
    (htotal : total ≠ 0) (hscale : scale ≠ 0) :
    centerOfMassCoordinate (fun i => scale * charge i) position (scale * total) =
      centerOfMassCoordinate charge position total := by
  unfold centerOfMassCoordinate
  calc
    (∑ site, position site * (scale * charge site)) / (scale * total) =
        (scale * (∑ site, position site * charge site)) / (scale * total) := by
      congr 1
      calc
        (∑ site, position site * (scale * charge site)) =
            ∑ site, scale * (position site * charge site) := by
          apply Finset.sum_congr rfl
          intro site hsite
          ring
        _ = scale * (∑ site, position site * charge site) := by
          rw [Finset.mul_sum]
    _ = (∑ site, position site * charge site) / total := by
      field_simp [htotal, hscale]

end
end LeanNoether
