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

public import LeanPool.LatticeDiracDerivation.QuaternionMultiplication

/-!
# The full sphere of compatible imaginary units
-/

@[expose] public section

namespace LeanDirac

noncomputable section

/-- A real-linear complex structure respecting the full free family. -/
structure CubeComplex (J : CubeEnd) : Prop extends CubeCommutes J where
  square : J * J = -1

theorem cubeK_complex : CubeComplex realCubeK := by
  refine ⟨cubeK_commutes, ?_⟩
  exact LinearMap.ext realCubeK_square

theorem cubeA_complex : CubeComplex cubeA := by
  refine ⟨cubeA_commutes, ?_⟩
  exact LinearMap.ext cubeA_square

namespace CubeQuat

/-- Purely imaginary quaternions whose three imaginary coefficients have unit length. -/
def OnSphere (q : CubeQuat) : Prop :=
  q.r = 0 ∧ q.i^2 + q.j^2 + q.k^2 = 1

theorem square_iff (q : CubeQuat) : q.prod q = scalar (-1) ↔ q.OnSphere := by
  constructor
  · intro h
    have hr := congrArg CubeQuat.r h
    have hi := congrArg CubeQuat.i h
    have hj := congrArg CubeQuat.j h
    have hk := congrArg CubeQuat.k h
    simp only [prod, scalar] at hr hi hj hk
    have hz : q.r = 0 := by
      by_contra hn
      have cancel (t : ℝ) (e : q.r * t = 0) := (mul_eq_zero.mp e).resolve_left hn
      have ei := cancel q.i (by nlinarith)
      have ej := cancel q.j (by nlinarith)
      have ek := cancel q.k (by nlinarith)
      rw [ei, ej, ek] at hr
      nlinarith [sq_nonneg q.r]
    exact ⟨hz, by rw [hz] at hr; nlinarith⟩
  · rintro ⟨hz, hu⟩
    ext <;> simp only [prod, scalar, hz] <;> nlinarith

theorem complex_iff (q : CubeQuat) : CubeComplex q.act ↔ q.OnSphere := by
  have e : (scalar (-1)).act = -1 := by
    apply LinearMap.ext
    intro f
    funext c
    simp [act_apply, scalar]
  rw [← square_iff, ← cubeAct_injective.eq_iff, act_prod, e]
  exact ⟨fun h => h.square, fun h => ⟨q.commutes, h⟩⟩

/-- Euclidean inner product of the imaginary parts. -/
def dot (p q : CubeQuat) : ℝ := p.i*q.i + p.j*q.j + p.k*q.k

theorem polar (p q : CubeQuat) (hp : p.r = 0) (hq : q.r = 0) :
    p.act * q.act + q.act * p.act = (-2 * p.dot q) • (1 : CubeEnd) := by
  rw [← act_prod, ← act_prod]
  apply LinearMap.ext
  intro f
  funext c
  simp only [LinearMap.add_apply, LinearMap.smul_apply, act_apply, prod, hp, hq,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_apply_eq_self, dot]
  ring

theorem perpendicular_iff (p q : CubeQuat) (hp : p.OnSphere) (hq : q.OnSphere) :
    p.act * q.act + q.act * p.act = 0 ↔ p.dot q = 0 := by
  rw [polar p q hp.1 hq.1]
  constructor
  · intro h
    have e := congrFun (LinearMap.congr_fun h (fun _ => 1)) 0
    simpa using e
  · intro h
    rw [h, mul_zero, zero_smul]

end CubeQuat

theorem cube_complex_sphere (J : CubeEnd) :
    CubeComplex J ↔ ∃! q : CubeQuat, q.OnSphere ∧ q.act = J := by
  constructor
  · intro h
    obtain ⟨q, rfl, hu⟩ := (cube_commutant_classification J).mp h.toCubeCommutes
    exact ⟨q, ⟨q.complex_iff.mp h, rfl⟩, fun p hp => hu p hp.2⟩
  · rintro ⟨q, ⟨h, rfl⟩, _⟩
    exact q.complex_iff.mpr h

end

end LeanDirac
