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

public import LeanPool.LatticeDiracDerivation.Gauge.Frames
public import Mathlib.Analysis.Quaternion

/-! # Continuous local product charts for the quaternion Hopf map -/

@[expose] public section
namespace LeanGauge
open LeanDirac
noncomputable section

open Quaternion

/-- Imaginary unit sphere, given by the quaternion square equation. -/
abbrev Base := {j : Q // j*j = -1}
/-- Unit frames in the quaternion algebra. -/
abbrev Total := {q : Q // UnitQ q}
/-- Unit phases in the reference plane. -/
abbrev Fiber := {z : Q // Phase z}

theorem base_iff (j : Q) : j*j = -1 ↔ (coords j).OnSphere := by
  rw [← (coords j).square_iff, ← coords_mul]
  have m : coords (-1) = CubeQuat.scalar (-1) := by
    apply CubeQuat.ext <;> simp [coords, CubeQuat.scalar]
  rw [← m, coords.injective.eq_iff]

/-- Orientation represented by a unit frame. -/
def project (q : Total) : Base :=
  ⟨hopf q, (base_iff _).mpr ((coords _).complex_iff.mp (hopf_complex q.property))⟩

theorem continuous_project : Continuous project :=
  Continuous.subtype_mk
    (((continuous_subtype_val.mul continuous_const).mul
      (continuous_subtype_val.inv₀ (fun q : Total => q.property.ne)))) _

/-- An unnormalized intertwiner. Seeds 1 and A give complementary charts. -/
def raw (r : Q) (j : Base) : Q := r - j.val*r*north

theorem north_sq : north*north = -1 :=
  (base_iff _).mpr ((coords north).complex_iff.mp (by
    change CubeComplex (rep north)
    rw [rep_north]
    exact cubeK_complex))

theorem raw_law (r : Q) (j : Base) : raw r j * north = j.val * raw r j := by
  unfold raw
  rw [sub_mul, mul_assoc _ north, north_sq, mul_sub, ← mul_assoc j.val,
    ← mul_assoc j.val, j.property]
  simp [add_comm]

/-- Alternative reference axis for the second patch. -/
def seedA : Q := coords.symm CubeQuat.axisA

theorem cover (j : Base) : raw 1 j ≠ 0 ∨ raw seedA j ≠ 0 := by
  by_cases h : raw 1 j = 0
  · right
    have hn : north ≠ 0 := by
      intro e
      have m := north_sq
      simp [e] at m
    have hj : j.val = -north := by
      apply mul_right_cancel₀ hn
      rw [neg_mul, north_sq, neg_neg]
      simpa [raw] using (sub_eq_zero.mp h).symm
    have v : raw seedA j = (⟨0,2,0,0⟩ : Q) := by
      rw [raw, hj]
      apply Quaternion.ext <;>
        norm_num [seedA, north, coords, CubeQuat.axisA, CubeQuat.axisK,
          Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    rw [v]
    intro e
    have hi := congrArg QuaternionAlgebra.imI e
    norm_num at hi
  · exact Or.inl h

/-- Orientations where the chosen seed gives a nonzero lift. -/
abbrev domain (r : Q) := {j : Base // raw r j ≠ 0}

theorem raw_continuous (r : Q) : Continuous (raw r) :=
  continuous_const.sub ((continuous_subtype_val.mul continuous_const).mul continuous_const)

theorem domain_open (r : Q) : IsOpen {j : Base | raw r j ≠ 0} :=
  isOpen_ne_fun (raw_continuous r) continuous_const

/-- Normalized lift for this seed. -/
def liftQ (r : Q) (j : domain r) : Q :=
  ‖raw r j.val‖⁻¹ • raw r j.val

theorem lift_continuous (r : Q) : Continuous (liftQ r) := by
  have c := (raw_continuous r).comp (continuous_subtype_val (p := fun j => raw r j ≠ 0))
  exact (c.norm.inv₀ (fun j => norm_ne_zero_iff.mpr j.property)).smul c

theorem lift_unit (r : Q) (j : domain r) : UnitQ (liftQ r j) := by
  have hn := norm_ne_zero_iff.mpr j.property
  rw [UnitQ, liftQ, Quaternion.normSq_eq_norm_mul_self, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn, one_mul]

theorem lift_projects (r : Q) (j : domain r) : hopf (liftQ r j) = j.val.val := by
  have h : liftQ r j * north = j.val.val * liftQ r j := by
    rw [liftQ, smul_mul_assoc, mul_smul_comm, raw_law]
  rw [hopf, h, mul_assoc, mul_inv_cancel₀ (lift_unit r j).ne, mul_one]

/-- Unit frames above the selected patch. -/
abbrev Patch (r : Q) := {q : Total // raw r (project q) ≠ 0}

/-- Orientation of a frame in the patch. -/
def baseOf (r : Q) (q : Patch r) : domain r := ⟨project q.val, q.property⟩

/-- Extract the orientation and residual phase. -/
def unpack (r : Q) (q : Patch r) : domain r × Fiber :=
  let j := baseOf r q
  (j, ⟨(liftQ r j)⁻¹ * q.val.val,
    (hopf_fiber (lift_unit r j) q.val.property).mp (lift_projects r j)⟩)

theorem assemble_base (r : Q) (j : domain r) (z : Fiber) :
    hopf (liftQ r j * z.val) = j.val.val := by
  have u := lift_unit r j
  have e := (hopf_fiber u (u.mul z.property.1)).mpr (by
    rw [inv_mul_cancel_left₀ u.ne]
    exact z.property)
  exact e.symm.trans (lift_projects r j)

/-- Reconstruct a frame from its orientation and phase. -/
def assemble (r : Q) (v : domain r × Fiber) : Patch r :=
  ⟨⟨liftQ r v.1 * v.2.val, (lift_unit r v.1).mul v.2.property.1⟩, by
    have e : project ⟨liftQ r v.1 * v.2.val, (lift_unit r v.1).mul v.2.property.1⟩ =
        v.1.val := Subtype.ext (assemble_base r v.1 v.2)
    rw [e]
    exact v.1.property⟩

/-- The preimage of either patch is homeomorphic to that patch times the circle. -/
def chart (r : Q) : Patch r ≃ₜ (domain r × Fiber) where
  toFun := unpack r
  invFun := assemble r
  left_inv q := Subtype.ext (Subtype.ext (mul_inv_cancel_left₀
    (lift_unit r (baseOf r q)).ne q.val.val))
  right_inv v := by
    have e : baseOf r (assemble r v) = v.1 := Subtype.ext (Subtype.ext
      (assemble_base r v.1 v.2))
    apply Prod.ext
    · exact e
    · apply Subtype.ext
      change (liftQ r (baseOf r (assemble r v)))⁻¹ * (liftQ r v.1 * v.2.val) = v.2.val
      rw [e, inv_mul_cancel_left₀ (lift_unit r v.1).ne]
  continuous_toFun := by
    have c : Continuous (baseOf r) :=
      (continuous_project.comp continuous_subtype_val).subtype_mk _
    exact c.prodMk ((((lift_continuous r).comp c).inv₀
      (fun q => (lift_unit r (baseOf r q)).ne)).mul
        (continuous_subtype_val.comp continuous_subtype_val) |>.subtype_mk _)
  continuous_invFun := by
    exact ((((lift_continuous r).comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _).subtype_mk _

end
end LeanGauge
