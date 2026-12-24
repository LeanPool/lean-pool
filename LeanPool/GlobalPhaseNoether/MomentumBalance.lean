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

def coordinate (_axis : Fin 3) (_site : Site) : ℝ :=
  0

def edgeDisplacement (axis : Fin 3) (geometry : C19Lattice Site)
    (edge : C19Edge Site) : ℝ :=
  coordinate axis (c19Bond geometry edge).target -
    coordinate axis (c19Bond geometry edge).source +
    c19Coord axis edge.2

def bondMoment (axis : Fin 3) (geometry : C19Lattice Site)
    (state : State Site) : ℝ :=
  ∑ edge : C19Edge Site,
    edgeDisplacement axis geometry edge * c19BondCurrent geometry state edge

omit [Fintype Site] in
theorem edgeDisplacement_reverse (axis : Fin 3) (geometry : C19Lattice Site)
    (edge : C19Edge Site) :
    edgeDisplacement axis geometry (reverseC19Edge geometry edge) =
      -edgeDisplacement axis geometry edge := by
  unfold edgeDisplacement
  change coordinate axis (c19Bond geometry edge).source -
      coordinate axis (c19Bond geometry edge).target +
      (c19Coord axis (c19Reverse edge.2) : ℝ) =
    -(coordinate axis (c19Bond geometry edge).target -
      coordinate axis (c19Bond geometry edge).source +
      (c19Coord axis edge.2 : ℝ))
  rw [c19_reverse_coord]
  norm_num [Int.cast_neg]
  ring

omit [Fintype Site] in
theorem bondMoment_pair_double (axis : Fin 3) (geometry : C19Lattice Site)
    (state : State Site) (edge : C19Edge Site) :
    edgeDisplacement axis geometry edge * c19BondCurrent geometry state edge +
      edgeDisplacement axis geometry (reverseC19Edge geometry edge) *
        c19BondCurrent geometry state (reverseC19Edge geometry edge) =
      2 * (edgeDisplacement axis geometry edge *
        c19BondCurrent geometry state edge) := by
  rw [edgeDisplacement_reverse, c19BondCurrent_reverse]
  ring

def weightedOffsetSum (axis : Fin 3) : ℝ :=
  ∑ n : C19Neighbor, c19Weight n * (c19Coord axis n : ℝ)

def weightedSecondMoment (axis axis' : Fin 3) : ℝ :=
  ∑ n : C19Neighbor,
    c19Weight n * (c19Coord axis n : ℝ) * (c19Coord axis' n : ℝ)

theorem weighted_second_moment_symmetric (axis axis' : Fin 3) :
    weightedSecondMoment axis axis' = weightedSecondMoment axis' axis := by
  unfold weightedSecondMoment
  apply Finset.sum_congr rfl
  intro n hn
  ring

def centerOfMassCoordinate (charge : Site → ℝ)
    (position : Site → ℝ) (total : ℝ) : ℝ :=
  (∑ site, position site * charge site) / total

theorem centerOfMassCoordinate_zero_charge
    (charge : Site → ℝ) (position : Site → ℝ) (total : ℝ)
    (hzero : ∀ site, charge site = 0) (_htotal : total ≠ 0) :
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

