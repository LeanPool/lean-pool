/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
/-
Downstream port of gpartin/LeanStressEnergyDerivation at fafdcd9bffcc3a0e0457168619d78bc5fb8c193c.
The MIT source notice is retained in LeanPool/C19StressEnergy.lean.
-/
module

public import LeanPool.C19StressEnergy.CenteredBalance

/-! # Geometric vector flux along directed C19 bonds -/

@[expose] public section

namespace StressEnergy

open BigOperators LeanDirac C19Core.CoarseGraining

noncomputable section

variable {Site : Type} [Fintype Site]

/-- Squared length of a C19 offset in the cube coordinates. -/
def directionLengthSq (n : C19Neighbor) : ℝ :=
  ∑ a : Fin 3, (c19Coord a n : ℝ) ^ 2

-- The proof checks all eighteen C19 offsets and their three coordinates by normalization.
private theorem directionLengthSqInt_eq (n : C19Neighbor) :
    (∑ a : Fin 3, c19Coord a n ^ 2) = if n.val < 6 then (1 : ℤ) else 2 := by
  fin_cases n <;> decide

theorem directionLengthSq_eq (n : C19Neighbor) :
    directionLengthSq n = if n.val < 6 then 1 else 2 := by
  rw [show directionLengthSq n = ((∑ a : Fin 3, c19Coord a n ^ 2 : ℤ) : ℝ) by
    simp [directionLengthSq]]
  rw [directionLengthSqInt_eq]
  split_ifs <;> norm_num

theorem directionLengthSq_pos (n : C19Neighbor) : 0 < directionLengthSq n := by
  rw [directionLengthSq_eq]
  split_ifs <;> norm_num

/-- The native action supplies this directed bond's scalar power. -/
def directedBondPower (g : C19Lattice Site) (q v : State Site)
    (e : C19Edge Site) : ℝ :=
  let b := c19Bond g e
  (pair (endpointGradient q b b.source) (atSite v b.source) +
    pair (endpointGradient q b b.target) (atSite v b.target)) / 2

/-- C19-covariant vector representation of directed bond power: parallel to the
native offset and normalized by its actual face or edge length. -/
def directedEnergyFlux (g : C19Lattice Site) (q v : State Site)
    (e : C19Edge Site) (a : Fin 3) : ℝ :=
  (c19Coord a e.2 : ℝ) / directionLengthSq e.2 * directedBondPower g q v e

omit [Fintype Site] in
/-- The spatial projection recovers exactly the bond power from the same action.
The factor is one on faces and one half on edges, fixed by C19 geometry. -/
theorem directedEnergyFlux_projection (g : C19Lattice Site) (q v : State Site)
    (e : C19Edge Site) :
    (∑ a : Fin 3, (c19Coord a e.2 : ℝ) * directedEnergyFlux g q v e a) =
      directedBondPower g q v e := by
  unfold directedEnergyFlux
  have hn := directionLengthSq_pos e.2
  have hne : directionLengthSq e.2 ≠ 0 := ne_of_gt hn
  calc
    (∑ a : Fin 3, (c19Coord a e.2 : ℝ) *
        ((c19Coord a e.2 : ℝ) / directionLengthSq e.2 *
          directedBondPower g q v e)) =
      (∑ a : Fin 3, (c19Coord a e.2 : ℝ) ^ 2) /
        directionLengthSq e.2 * directedBondPower g q v e := by
          rw [Finset.sum_div, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          ring
    _ = directedBondPower g q v e := by
      rw [show (∑ a : Fin 3, (c19Coord a e.2 : ℝ) ^ 2) =
          directionLengthSq e.2 by rfl]
      field_simp

/-- Among vector fluxes parallel to the C19 bond, the projection condition
determines the coefficient uniquely. This does not assert a full momentum flux. -/
theorem parallel_flux_unique (n : C19Neighbor) (P coeff : ℝ)
    (hprojection : (∑ a : Fin 3, (c19Coord a n : ℝ) *
      (coeff * (c19Coord a n : ℝ))) = P) :
    coeff = P / directionLengthSq n := by
  have hn := directionLengthSq_pos n
  have hne : directionLengthSq n ≠ 0 := ne_of_gt hn
  have hsum : coeff * directionLengthSq n = P := by
    calc
      coeff * directionLengthSq n =
          ∑ a : Fin 3, (c19Coord a n : ℝ) * (coeff * (c19Coord a n : ℝ)) := by
            unfold directionLengthSq
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            ring
      _ = P := hprojection
  exact (eq_div_iff hne).2 hsum

end
end StressEnergy
