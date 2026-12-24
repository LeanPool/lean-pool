/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.Core.Foundation
public import LeanPool.LatticeDiracDerivation.Core.SubstrateAction
public import LeanPool.LatticeDiracDerivation.Core.C19Geometry

/-! # Coordinate and action interfaces

This project keeps the conservation layer separate from the sector-specific
Dirac, Maxwell, and gravity readouts.  The finite real coordinate interface is
the form used by the proofs below; `nativeHamiltonian` records the exact
Hamiltonian supplied by the shared action modules. -/

@[expose] public section

namespace LeanNoether

open BigOperators
open LeanDirac
noncomputable section

variable {Site : Type} {I : Type}

/-- A finite real coordinate family. -/
abbrev Coordinate (I : Type) := I → ℝ

/-- The coordinate dot product. -/
def dot [Fintype I] (x y : Coordinate I) : ℝ :=
  ∑ i, x i * y i

/-- The squared coordinate norm. -/
def normSq [Fintype I] (x : Coordinate I) : ℝ := dot x x

theorem dot_comm [Fintype I] (x y : Coordinate I) : dot x y = dot y x := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem dot_zero_left [Fintype I] (y : Coordinate I) : dot 0 y = 0 := by
  simp [dot]

theorem dot_zero_right [Fintype I] (x : Coordinate I) : dot x 0 = 0 := by
  simp [dot]

theorem dot_add_left [Fintype I] (x y z : Coordinate I) :
    dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem dot_add_right [Fintype I] (x y z : Coordinate I) :
    dot x (y + z) = dot x y + dot x z := by
  rw [dot_comm, dot_add_left, dot_comm y, dot_comm z]

theorem dot_smul_left [Fintype I] (a : ℝ) (x y : Coordinate I) :
    dot (a • x) y = a * dot x y := by
  simp [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem dot_smul_right [Fintype I] (a : ℝ) (x y : Coordinate I) :
    dot x (a • y) = a * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem normSq_nonnegative [Fintype I] (x : Coordinate I) : 0 ≤ normSq x := by
  unfold normSq dot
  exact Finset.sum_nonneg (fun i hi => by simpa [pow_two] using sq_nonneg (x i))

/-- Quadratic kinetic energy on real coordinates. -/
def kinetic [Fintype I] (v : Coordinate I) : ℝ := normSq v / 2

/-- The sum of kinetic and potential terms along a finite path state. -/
def pathEnergy [Fintype I] (U : Coordinate I → ℝ)
    (q v : Coordinate I) : ℝ := kinetic v + U q

/-- The native Hamiltonian associated with a finite field state. -/
def nativeHamiltonian [Fintype Site]
    (state : LeanDirac.State Site) (velocity : LeanDirac.Velocity Site)
    (geometry : LeanDirac.C19Lattice Site) : ℝ :=
  LeanDirac.substrateC19Hamiltonian LeanDirac.chi0
    LeanDirac.chiKineticNormalization state velocity geometry

theorem kinetic_nonnegative [Fintype I] (v : Coordinate I) :
    0 ≤ kinetic v := by
  unfold kinetic
  exact div_nonneg (normSq_nonnegative v) (by norm_num)

theorem pathEnergy_eq [Fintype I] (U : Coordinate I → ℝ)
    (q v : Coordinate I) :
    pathEnergy U q v = dot v v / 2 + U q := by
  rfl

theorem dot_sum [Fintype I] (x : Coordinate I) (a b : ℝ) :
    dot x (fun i => a * x i + b * x i) = (a + b) * dot x x := by
  unfold dot
  calc
    (∑ i, x i * (a * x i + b * x i)) =
        ∑ i, (a * (x i * x i) + b * (x i * x i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = a * (∑ i, x i * x i) + b * (∑ i, x i * x i) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (a + b) * (∑ i, x i * x i) := by ring

end
end LeanNoether
