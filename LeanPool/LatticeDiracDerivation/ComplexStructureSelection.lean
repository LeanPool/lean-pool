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

public import LeanPool.LatticeDiracDerivation.OrientationCovariance

/-!
# Selection, residual symmetry and the obstruction to a preferred unit
-/

@[expose] public section

namespace LeanDirac

noncomputable section

namespace CubeQuat

/-- Quaternion coordinates of the signed yz flip K. -/
def axisK : CubeQuat := ⟨0, 0, 1, 0⟩

/-- Quaternion coordinates of the signed xy flip A. -/
def axisA : CubeQuat := ⟨0, 1, 0, 0⟩

theorem axisK_act : axisK.act = realCubeK := by simp [act, axisK]

theorem axisA_act : axisA.act = cubeA := by simp [act, axisA]

/-- Fixing the oriented yz choice leaves exactly the complex scalar plane. -/
theorem centralizer_K (q : CubeQuat) :
    q.act * realCubeK = realCubeK * q.act ↔ q.i = 0 ∧ q.k = 0 := by
  rw [← axisK_act, ← act_prod, ← act_prod, cubeAct_injective.eq_iff]
  constructor
  · intro h
    have hi := congrArg CubeQuat.i h
    have hk := congrArg CubeQuat.k h
    simp [prod, axisK] at hi hk
    constructor <;> linarith
  · rintro ⟨hi, hk⟩
    ext <;> simp [prod, axisK, hi, hk]

theorem centralizer_A (q : CubeQuat) :
    q.act * cubeA = cubeA * q.act ↔ q.j = 0 ∧ q.k = 0 := by
  rw [← axisA_act, ← act_prod, ← act_prod, cubeAct_injective.eq_iff]
  constructor
  · intro h
    have hj := congrArg CubeQuat.j h
    have hk := congrArg CubeQuat.k h
    simp [prod, axisA] at hj hk
    constructor <;> linarith
  · rintro ⟨hj, hk⟩
    ext <;> simp [prod, axisA, hj, hk]

/-- The norm-preserving part of that plane is a circle. -/
theorem residual_circle (q : CubeQuat) :
    (q.act * realCubeK = realCubeK * q.act ∧ ∀ f, cubeWeight (q.act f) = cubeWeight f) ↔
      q.i = 0 ∧ q.k = 0 ∧ q.r^2 + q.j^2 = 1 := by
  rw [centralizer_K, cube_isometry_iff]
  constructor
  · rintro ⟨⟨hi, hk⟩, h⟩
    exact ⟨hi, hk, by simpa [lengthSq, hi, hk] using h⟩
  · rintro ⟨hi, hk, h⟩
    exact ⟨⟨hi, hk⟩, by simpa [lengthSq, hi, hk] using h⟩

end CubeQuat

/-- An operator in the commutant commuting with every other member is a real scalar. -/
theorem cube_center {F : CubeEnd} (hf : CubeCommutes F) :
    (∀ G : CubeEnd, CubeCommutes G → F * G = G * F) ↔ ∃ t : ℝ, F = t • (1 : CubeEnd) := by
  constructor
  · intro h
    obtain ⟨q, rfl, _⟩ := (cube_commutant_classification F).mp hf
    obtain ⟨hi, hk⟩ := q.centralizer_K.mp (h realCubeK cubeK_commutes)
    have hj := (q.centralizer_A.mp (h cubeA cubeA_commutes)).1
    exact ⟨q.r, by simp [CubeQuat.act, hi, hj, hk]⟩
  · rintro ⟨t, rfl⟩ G _
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- No compatible imaginary unit is invariant even under the two orthogonal frame changes. -/
theorem cube_no_preferred_unit {J : CubeEnd} (h : CubeComplex J) :
    ¬ (J * cubeA = cubeA * J ∧ J * realCubeK = realCubeK * J) := by
  obtain ⟨q, ⟨⟨_, hu⟩, rfl⟩, _⟩ := (cube_complex_sphere J).mp h
  rintro ⟨ha, hk⟩
  obtain ⟨hi, hk'⟩ := q.centralizer_K.mp hk
  have hj := (q.centralizer_A.mp ha).1
  norm_num [hi, hj, hk'] at hu

/-- Once the plane is fixed, the two orientations are the only possibilities. -/
theorem cube_axis_choices {J : CubeEnd} (h : CubeComplex J) :
    J * realCubeK = realCubeK * J ↔ J = realCubeK ∨ J = -realCubeK := by
  obtain ⟨q, ⟨⟨hr, hu⟩, rfl⟩, _⟩ := (cube_complex_sphere J).mp h
  constructor
  · intro he
    obtain ⟨hi, hk⟩ := q.centralizer_K.mp he
    have hj : (q.j - 1) * (q.j + 1) = 0 := by rw [hi, hk] at hu; nlinarith
    rcases mul_eq_zero.mp hj with e | e
    · left
      have v : q.j = 1 := by linarith
      simp [CubeQuat.act, hr, hi, hk, v]
    · right
      have v : q.j = -1 := by linarith
      apply LinearMap.ext
      intro f
      funext c
      simp [CubeQuat.act_apply, hr, hi, hk, v]
  · rintro (he | he)
    · rw [he]
    · rw [he]
      apply LinearMap.ext
      intro f
      change -(realCubeK (realCubeK f)) = realCubeK (-realCubeK f)
      rw [map_neg]

/-- One oriented matrix entry suffices, even without a separate plane constraint. -/
theorem cube_oriented_entry {J : CubeEnd} (h : CubeComplex J) :
    J (cubeBasis 0) 3 = -1 ↔ J = realCubeK := by
  obtain ⟨q, ⟨⟨hr, hu⟩, rfl⟩, _⟩ := (cube_complex_sphere J).mp h
  have entry : -q.act (cubeBasis 0) 3 = q.j := congrArg CubeQuat.j (cubeRead_act q)
  constructor
  · intro e
    have hj : q.j = 1 := by linarith
    rw [hj] at hu
    have hi : q.i = 0 := by nlinarith [sq_nonneg q.k]
    have hk : q.k = 0 := by nlinarith [sq_nonneg q.i]
    simp [CubeQuat.act, hr, hi, hj, hk]
  · intro e
    rw [e]
    simp [realCubeK_apply, cubeBasis, cubicalBit2, cubicalFlip1, cubicalFlip2]

end

end LeanDirac
