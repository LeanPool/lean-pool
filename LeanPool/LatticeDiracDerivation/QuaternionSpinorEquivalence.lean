/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDiracDerivation at commit 6d625e07be36489b870455d68f3496227b8eb442.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.ComplexStructureSphere

/-!
# Two quaternion amplitudes and the invariant real norm
-/

@[expose] public section

namespace LeanDirac

noncomputable section

/-- Even and odd parity blocks, both referred to the same left action. -/
def cubePair (f : RealCube) : CubeQuat × CubeQuat :=
  (⟨f 0, -f 6, -f 3, -f 5⟩, ⟨f 1, -f 7, f 2, f 4⟩)

/-- Reconstruct a cube from the even and odd quaternion coefficients. -/
def fromCubePair (v : CubeQuat × CubeQuat) : RealCube :=
  v.1.act (cubeBasis 0) + v.2.act (cubeBasis 1)

theorem fromCubePair_pair (f : RealCube) : fromCubePair (cubePair f) = f := by
  funext c
  fin_cases c <;>
    simp [fromCubePair, cubePair, CubeQuat.act_apply, cubeA_apply, realCubeK_apply,
      cubicalBit1, cubicalBit2, cubicalFlip0, cubicalFlip1, cubicalFlip2, cubeBasis]

theorem cubePair_from (v : CubeQuat × CubeQuat) : cubePair (fromCubePair v) = v := by
  ext <;>
    simp [fromCubePair, cubePair, CubeQuat.act_apply, cubeA_apply, realCubeK_apply,
      cubicalBit1, cubicalBit2, cubicalFlip0, cubicalFlip1, cubicalFlip2, cubeBasis]

/-- Bijection between eight real amplitudes and two parity-ordered quaternions. -/
def cubeQuaternionSpinor : RealCube ≃ CubeQuat × CubeQuat where
  toFun := cubePair
  invFun := fromCubePair
  left_inv := fromCubePair_pair
  right_inv := cubePair_from

/-- The same quaternion acts on both components. -/
theorem cubePair_action (q : CubeQuat) (f : RealCube) :
    cubePair (q.act f) = (q.prod (cubePair f).1, q.prod (cubePair f).2) := by
  apply cubeQuaternionSpinor.symm.injective
  change fromCubePair (cubePair (q.act f)) = fromCubePair _
  rw [fromCubePair_pair]
  conv => lhs; rw [← fromCubePair_pair f]
  simp only [fromCubePair, CubeQuat.act_prod, mul_apply_eq_comp, map_add]

/-- Every cube has a unique expansion in two quaternion coefficients. -/
theorem cube_two_generators (f : RealCube) :
    ∃! v : CubeQuat × CubeQuat, v.1.act (cubeBasis 0) + v.2.act (cubeBasis 1) = f := by
  refine ⟨cubePair f, fromCubePair_pair f, ?_⟩
  intro v hv
  change fromCubePair v = f at hv
  rw [← hv, cubePair_from]

/-- Sum of squared real amplitudes over the eight corners. -/
def cubeWeight (f : RealCube) : ℝ := ∑ c, (f c)^2

theorem cubeWeight_pair (f : RealCube) :
    cubeWeight f = (cubePair f).1.lengthSq + (cubePair f).2.lengthSq := by
  simp only [cubeWeight, Fin.sum_univ_succ, cubePair, CubeQuat.lengthSq]
  norm_num
  ring

theorem cubeWeight_action (q : CubeQuat) (f : RealCube) :
    cubeWeight (q.act f) = q.lengthSq * cubeWeight f := by
  rw [cubeWeight_pair, cubePair_action, cubeWeight_pair f]
  simp only [CubeQuat.lengthSq_prod, mul_add]

theorem cubeWeight_basis : cubeWeight (cubeBasis 0) = 1 := by
  simp [cubeWeight, cubeBasis]

theorem cube_isometry_iff (q : CubeQuat) :
    (∀ f, cubeWeight (q.act f) = cubeWeight f) ↔ q.lengthSq = 1 := by
  constructor
  · intro h
    simpa only [cubeWeight_action, cubeWeight_basis, mul_one] using h (cubeBasis 0)
  · intro h f
    rw [cubeWeight_action, h, one_mul]

/-- Orthogonality follows from compatibility and the square law alone. -/
theorem CubeComplex.isometry {J : CubeEnd} (h : CubeComplex J) (f : RealCube) :
    cubeWeight (J f) = cubeWeight f := by
  obtain ⟨q, ⟨⟨hr, hu⟩, rfl⟩, _⟩ := (cube_complex_sphere J).mp h
  apply (cube_isometry_iff q).mpr _ f
  simpa [CubeQuat.lengthSq, hr] using hu

theorem cubeWeight_smul (t : ℝ) (f : RealCube) : cubeWeight (t • f) = t^2 * cubeWeight f := by
  simp [cubeWeight, mul_pow, Finset.mul_sum]

end

end LeanDirac
