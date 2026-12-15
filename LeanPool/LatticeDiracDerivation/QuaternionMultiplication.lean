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

public import LeanPool.LatticeDiracDerivation.RealCommutantClassification

/-!
# Composition, conjugation and inversion in cube coordinates
-/

@[expose] public section

namespace LeanDirac

noncomputable section

namespace CubeQuat

/-- Hamilton multiplication in the order in which endomorphisms compose. -/
def prod (p q : CubeQuat) : CubeQuat :=
  ⟨p.r*q.r - p.i*q.i - p.j*q.j - p.k*q.k,
   p.r*q.i + p.i*q.r + p.j*q.k - p.k*q.j,
   p.r*q.j - p.i*q.k + p.j*q.r + p.k*q.i,
   p.r*q.k + p.i*q.j - p.j*q.i + p.k*q.r⟩

theorem act_prod (p q : CubeQuat) : (p.prod q).act = p.act * q.act := by
  apply LinearMap.ext
  intro f
  simp only [mul_apply_eq_comp, act_apply, map_add, map_smul, cubeA_anticommutes_K,
    cubeA_square, realCubeK_square, map_neg, neg_neg, prod]
  funext c
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

theorem prod_assoc (p q s : CubeQuat) : (p.prod q).prod s = p.prod (q.prod s) := by
  apply cubeAct_injective
  simp only [act_prod, mul_assoc]

/-- Embed a real scalar as a quaternion with vanishing imaginary part. -/
def scalar (t : ℝ) : CubeQuat := ⟨t, 0, 0, 0⟩

theorem act_scalar (t : ℝ) : (scalar t).act = t • (1 : CubeEnd) := by
  simp [act, scalar]

/-- Quaternion conjugation reverses all three imaginary coefficients. -/
def conj (p : CubeQuat) : CubeQuat := ⟨p.r, -p.i, -p.j, -p.k⟩

/-- Sum of the squares of the four real quaternion coordinates. -/
def lengthSq (p : CubeQuat) : ℝ := p.r^2 + p.i^2 + p.j^2 + p.k^2

theorem prod_conj (p : CubeQuat) : p.prod p.conj = scalar p.lengthSq := by
  ext <;> simp only [prod, conj, lengthSq, scalar] <;> ring

theorem conj_prod (p : CubeQuat) : p.conj.prod p = scalar p.lengthSq := by
  ext <;> simp only [prod, conj, lengthSq, scalar] <;> ring

theorem lengthSq_prod (p q : CubeQuat) :
    (p.prod q).lengthSq = p.lengthSq * q.lengthSq := by
  simp only [lengthSq, prod]
  ring

theorem lengthSq_zero (p : CubeQuat) : p.lengthSq = 0 ↔ p = scalar 0 := by
  constructor
  · intro h
    unfold lengthSq at h
    ext <;> simp only [scalar] <;> nlinarith [sq_nonneg p.r, sq_nonneg p.i,
      sq_nonneg p.j, sq_nonneg p.k]
  · rintro rfl
    norm_num [scalar, lengthSq]

theorem act_zero (p : CubeQuat) : p.act = 0 ↔ p = scalar 0 := by
  rw [← cubeAct_injective.eq_iff (a := p) (b := scalar 0), act_scalar, zero_smul]

/-- Division by the squared length gives a two-sided inverse. -/
def inverse (p : CubeQuat) : CubeQuat := (scalar p.lengthSq⁻¹).prod p.conj

theorem inverse_left (p : CubeQuat) (h : p ≠ scalar 0) :
    p.inverse.act * p.act = 1 := by
  have hn := mt p.lengthSq_zero.mp h
  rw [← act_prod, inverse, prod_assoc, conj_prod, act_prod, act_scalar, act_scalar,
    smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hn, one_smul]

theorem inverse_right (p : CubeQuat) (h : p ≠ scalar 0) :
    p.act * p.inverse.act = 1 := by
  have hn := mt p.lengthSq_zero.mp h
  rw [inverse, act_prod, act_scalar, smul_mul_assoc, one_mul, mul_smul_comm,
    ← act_prod, prod_conj, act_scalar, smul_smul, inv_mul_cancel₀ hn, one_smul]

end CubeQuat

/-- Every nonzero intertwiner of all modes is invertible and its inverse also intertwines. -/
theorem CubeCommutes.unit {F : CubeEnd} (h : CubeCommutes F) (hne : F ≠ 0) :
    ∃ G : CubeEnd, CubeCommutes G ∧ G * F = 1 ∧ F * G = 1 := by
  obtain ⟨q, rfl, _⟩ := (cube_commutant_classification F).mp h
  have hn := mt q.act_zero.mpr hne
  exact ⟨q.inverse.act, q.inverse.commutes, q.inverse_left hn, q.inverse_right hn⟩

end

end LeanDirac
