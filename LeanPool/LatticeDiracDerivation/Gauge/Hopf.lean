/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
a45d64dff55ceb987c238a5996aa9732f9dd1b28.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.ComplexStructureSelection
public import Mathlib.Algebra.Quaternion

/-! # The cube Hopf map, its image and its exact fibers -/

@[expose] public section
namespace LeanGauge
open LeanDirac
noncomputable section

/-- Real quaternions in the cube basis. -/
abbrev Q := Quaternion ℝ

/-- Identify the audited cube coordinates with the Mathlib division algebra. -/
def coords : Q ≃ CubeQuat where
  toFun q := ⟨q.re, q.imI, q.imJ, q.imK⟩
  invFun q := ⟨q.r, q.i, q.j, q.k⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem coords_mul (p q : Q) : coords (p*q) = (coords p).prod (coords q) := by
  apply CubeQuat.ext
  · exact Quaternion.re_mul p q
  · exact Quaternion.imI_mul p q
  · exact Quaternion.imJ_mul p q
  · exact Quaternion.imK_mul p q

theorem length_coords (q : Q) : (coords q).lengthSq = Quaternion.normSq q :=
  (Quaternion.normSq_def' q).symm

/-- Action on the eight real cube entries. -/
def rep (q : Q) := (coords q).act

theorem rep_mul (p q : Q) : rep (p*q) = rep p * rep q := by
  unfold rep
  rw [coords_mul, CubeQuat.act_prod]

theorem rep_one : rep 1 = 1 := by
  change (CubeQuat.scalar 1).act = 1
  rw [CubeQuat.act_scalar, one_smul]

theorem rep_inj : Function.Injective rep := cubeAct_injective.comp coords.injective

/-- Reference imaginary unit K. -/
def north : Q := coords.symm CubeQuat.axisK

theorem rep_north : rep north = realCubeK := CubeQuat.axisK_act

/-- Predicate for unit quaternion norm. -/
def UnitQ (q : Q) := Quaternion.normSq q = 1

theorem UnitQ.ne {q : Q} (h : UnitQ q) : q ≠ 0 :=
  Quaternion.normSq_ne_zero.mp (by rw [show Quaternion.normSq q = 1 from h]; norm_num)

theorem UnitQ.inv {q : Q} (h : UnitQ q) : UnitQ q⁻¹ := by
  unfold UnitQ at *
  rw [Quaternion.normSq_inv, h, inv_one]

theorem UnitQ.mul {p q : Q} (h : UnitQ p) (k : UnitQ q) : UnitQ (p*q) := by
  unfold UnitQ at *
  rw [map_mul, h, k, one_mul]

/-- Conjugate the reference unit by a frame. -/
def hopf (q : Q) := q * north * q⁻¹

theorem hopf_complex {q : Q} (h : UnitQ q) : CubeComplex (rep (hopf q)) := by
  refine ⟨(coords _).commutes, ?_⟩
  have cancel : rep q⁻¹ * rep q = 1 := by rw [← rep_mul, inv_mul_cancel₀ h.ne, rep_one]
  have cancel' : rep q * rep q⁻¹ = 1 := by rw [← rep_mul, mul_inv_cancel₀ h.ne, rep_one]
  rw [hopf, rep_mul, rep_mul, rep_north]
  calc
    _ = rep q * (realCubeK * (rep q⁻¹ * rep q) * realCubeK) * rep q⁻¹ := by simp only [mul_assoc]
    _ = -1 := by
      rw [cancel, mul_one, cubeK_complex.square]
      apply LinearMap.ext
      intro f
      change rep q (-(rep q⁻¹ f)) = -f
      rw [map_neg]
      exact congrArg Neg.neg (LinearMap.congr_fun cancel' f)

/-- Every fixed compatible cube orientation occurs. -/
theorem hopf_image (J : CubeEnd) :
    CubeComplex J ↔ ∃ q : Q, UnitQ q ∧ rep (hopf q) = J := by
  constructor
  · intro h
    obtain ⟨v, hv, he⟩ := cube_unit_transport h
    let u := coords.symm v
    have hu : UnitQ u := by rw [UnitQ, ← length_coords]; exact hv
    have eq : rep u * J = realCubeK * rep u := he
    refine ⟨u⁻¹, hu.inv, ?_⟩
    rw [hopf, inv_inv, rep_mul, rep_mul, rep_north, mul_assoc, ← eq, ← mul_assoc,
      ← rep_mul, inv_mul_cancel₀ hu.ne, rep_one, one_mul]
  · rintro ⟨q,h,rfl⟩
    exact hopf_complex h

/-- The residual circle is the real and K coordinate plane cut by the unit sphere. -/
def Phase (z : Q) := UnitQ z ∧ z.imI = 0 ∧ z.imK = 0

theorem phase_iff {z : Q} (h : UnitQ z) : Phase z ↔ z * north = north * z := by
  rw [← rep_inj.eq_iff, rep_mul, rep_mul, rep_north]
  exact ⟨fun k => (coords z).centralizer_K.mpr k.2,
    fun k => ⟨h, (coords z).centralizer_K.mp k⟩⟩

theorem hopf_fiber {p q : Q} (hp : UnitQ p) (hq : UnitQ q) :
    hopf p = hopf q ↔ Phase (p⁻¹*q) := by
  rw [phase_iff (hp.inv.mul hq)]
  constructor
  · intro e
    have d := congrArg (fun x => p⁻¹*x*q) e
    simp only [hopf, mul_assoc, inv_mul_cancel_left₀ hp.ne, inv_mul_cancel₀ hq.ne, mul_one] at d
    simpa only [mul_assoc] using d.symm
  · intro e
    have d := congrArg (fun x => p*x*q⁻¹) e
    simp only [mul_assoc, mul_inv_cancel_left₀ hp.ne, mul_inv_cancel₀ hq.ne, mul_one] at d
    simpa only [hopf, mul_assoc] using d.symm

end
end LeanGauge
