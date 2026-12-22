/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Pauli.Basic

/-! Real combinations of the existing cubical generators. -/

@[expose] public section

noncomputable section
namespace C19Pauli
open LeanDirac C19Heisenberg
open Complex (I)
open scoped ComplexConjugate

/-- Real coefficients in the ordered basis of cubical spin generators. -/
structure Direction where
  /-- Coefficient of the first cubical generator. -/
  x : ℝ
  /-- Coefficient of the second cubical generator. -/
  y : ℝ
  /-- Coefficient of the third cubical generator. -/
  z : ℝ

/-- Euclidean scalar product in the cubical generator basis. -/
def Direction.dot (u v : Direction) : ℝ := u.x*v.x + u.y*v.y + u.z*v.z

/-- Oriented vector product in the cubical generator basis. -/
def Direction.cross (u v : Direction) : Direction :=
  ⟨u.y*v.z-u.z*v.y, u.z*v.x-u.x*v.z, u.x*v.y-u.y*v.x⟩

/-- The three unit coordinate directions in cyclic order. -/
def axisDir : Axis → Direction
  | 0 => ⟨1,0,0⟩
  | 1 => ⟨0,1,0⟩
  | _ => ⟨0,0,1⟩

/-- Four-component spin operator for a real combination of cube directions. -/
def along (u : Direction) (z : CubicalCell4) : CubicalCell4 := fun j =>
  u.x * standardCubicalSpin 0 z j + u.y * standardCubicalSpin 1 z j +
    u.z * standardCubicalSpin 2 z j

theorem along_axis (a : Axis) (z : CubicalCell4) :
    along (axisDir a) z = standardCubicalSpin a z := by
  funext j
  fin_cases a <;> simp [axisDir, along]

/-- The actual two identical blocks in the imported coordinate convention. -/
def block (u : Direction) (q : UniformCell2) : UniformCell2
  | 0 => (-u.x * q 0 + (u.z - I * u.y) * q 1) / 2
  | _ => ((u.z + I * u.y) * q 0 + u.x * q 1) / 2

/-- First pair of spinor components in the Dirac readout. -/
def top (z : CubicalCell4) : UniformCell2 := fun j => z (Fin.castAdd 2 j)
/-- Second pair of spinor components in the Dirac readout. -/
def bot (z : CubicalCell4) : UniformCell2 := fun j => z (Fin.natAdd 2 j)

/-- The block entries are computed from transport generators. -/
theorem along_blocks (u : Direction) (z : CubicalCell4) :
    top (along u z) = block u (top z) ∧ bot (along u z) = block u (bot z) := by
  constructor <;> funext j <;> fin_cases j <;>
    simp [top, bot, along, block, standardCubicalSpin, standardCubicalPlaneBivector,
      standardCubicalGamma, cubicalStandardAlphaX, cubicalStandardAlphaY, cubicalStandardAlphaZ] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem along_linear (u : Direction) (c d : ℂ) (z w : CubicalCell4) :
    along u (fun j => c*z j + d*w j) = fun j => c*along u z j + d*along u w j := by
  funext j
  fin_cases j <;>
    simp [along, standardCubicalSpin, standardCubicalPlaneBivector, standardCubicalGamma,
      cubicalStandardAlphaX, cubicalStandardAlphaY, cubicalStandardAlphaZ] <;> ring

theorem along_adjoint (u : Direction) (z w : CubicalCell4) :
    cubicalCell4Inner (along u z) w = cubicalCell4Inner z (along u w) := by
  have expand (v : CubicalCell4) (f : Fin 4 → ℂ) :
      (∑ j, f j * along u v j) =
      u.x * (∑ j, f j * standardCubicalSpin 0 v j) +
      u.y * (∑ j, f j * standardCubicalSpin 1 v j) +
      u.z * (∑ j, f j * standardCubicalSpin 2 v j) := by
    simp only [along, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
    · apply Finset.sum_congr rfl
      intros
      ring
  unfold cubicalCell4Inner
  rw [expand]
  have h := standard_cubical_spin_is_hermitian
  unfold cubicalCell4Inner at h
  rw [h, h, h]
  simp only [along, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem block_product (u v : Direction) (z : UniformCell2) :
    block u (block v z) = fun j =>
      (u.dot v : ℂ) / 4 * z j + I / 2 * block (u.cross v) z j := by
  funext j
  fin_cases j <;> apply Complex.ext <;>
    simp [block, Direction.dot, Direction.cross, Complex.mul_re, Complex.mul_im] <;> ring

private theorem blocks_ext {z w : CubicalCell4} (ht : top z = top w) (hb : bot z = bot w) :
    z = w := by
  funext i
  fin_cases i
  · exact congrFun ht 0
  · exact congrFun ht 1
  · exact congrFun hb 0
  · exact congrFun hb 1

theorem along_product (u v : Direction) (z : CubicalCell4) :
    along u (along v z) = fun j =>
      (u.dot v : ℂ) / 4 * z j + I / 2 * along (u.cross v) z j := by
  apply blocks_ext
  · rw [(along_blocks _ _).1, (along_blocks _ _).1, block_product,
      ← (along_blocks _ _).1]
    rfl
  · rw [(along_blocks _ _).2, (along_blocks _ _).2, block_product,
      ← (along_blocks _ _).2]
    rfl

theorem along_square (u : Direction) (z : CubicalCell4) :
    along u (along u z) = fun j => (u.dot u : ℂ) / 4 * z j := by
  rw [along_product]
  simp [along, Direction.cross, mul_comm]

end C19Pauli
