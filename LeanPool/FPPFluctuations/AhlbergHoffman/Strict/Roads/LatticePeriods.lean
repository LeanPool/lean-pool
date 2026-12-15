/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Geometry
import LeanPool.FPPFluctuations.AhlbergHoffman.R418.Basic.Plane

/-! # Arithmetic progressions on which both patch displacements are lattice vectors

Clearing the rational denominators
gives one positive progression for both directions and any fixed subdivision.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.Roads

theorem exists_lattice_multiple {d : Plane} (hd : ∀ i : Fin 2, ∃ q : ℚ, d i = (q : ℝ)) :
    ∃ (q : ℕ+) (z : ℤ × ℤ), toPlane z = (q : ℝ) • d := by
  obtain ⟨a, ha⟩ := hd 0
  obtain ⟨b, hb⟩ := hd 1
  let q : ℕ+ := ⟨a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
  refine ⟨q, (a.num * b.den, b.num * a.den), ?_⟩
  apply (Convex.eq_iff _ _).2
  simp only [toPlane, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_mul, Int.cast_natCast, ha, hb]
  have ha0 : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_nz
  have hb0 : (b.den : ℝ) ≠ 0 := by exact_mod_cast b.den_nz
  change (a.num : ℝ) * b.den = (a.den * b.den : ℕ) * (a : ℝ) ∧
    (b.num : ℝ) * a.den = (a.den * b.den : ℕ) * (b : ℝ)
  rw [Rat.cast_def a, Rat.cast_def b, Nat.cast_mul]
  constructor <;> field_simp

theorem exists_common_lattice_multiple {a b : Plane}
    (ha : ∀ i : Fin 2, ∃ q : ℚ, a i = (q : ℝ))
    (hb : ∀ i : Fin 2, ∃ q : ℚ, b i = (q : ℝ)) :
    ∃ (q : ℕ+) (za zb : ℤ × ℤ), toPlane za = (q : ℝ) • a ∧ toPlane zb = (q : ℝ) • b := by
  obtain ⟨qa, za, hza⟩ := exists_lattice_multiple ha
  obtain ⟨qb, zb, hzb⟩ := exists_lattice_multiple hb
  refine ⟨qa * qb, (qb : ℕ) • za, (qa : ℕ) • zb, ?_, ?_⟩
  · rw [Shape.toPlane_nsmul, hza, smul_smul]
    congr 1
    change (qb : ℝ) * qa = ((qa : ℕ) * (qb : ℕ) : ℕ)
    push_cast
    ring
  · rw [Shape.toPlane_nsmul, hzb, smul_smul]
    congr 1
    change (qa : ℝ) * qb = ((qa : ℕ) * (qb : ℕ) : ℕ)
    push_cast
    rfl

theorem exists_patch_progression {μ : PlaneNorm} {f : FlatFace μ}
    (g : RoadGeometry f) (m : ℕ+) :
    ∃ q : ℕ+, ∀ n : ℕ+, q ∣ n →
      (∃ za : ℤ × ℤ, toPlane za = ((n : ℝ) / m) • directionA g) ∧
      (∃ zb : ℤ × ℤ, toPlane zb = ((n : ℝ) / m) • directionB g) := by
  obtain ⟨q, za, zb, hza, hzb⟩ := exists_common_lattice_multiple
    (rational_directionA g) (rational_directionB g)
  refine ⟨q * m, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := hn
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast m.ne_zero
  have he : (((q * m) * k : ℕ+) : ℝ) / (m : ℝ) = (k : ℝ) * q := by
    change (((q : ℕ) * (m : ℕ) * (k : ℕ) : ℕ) : ℝ) / m = (k : ℝ) * q
    push_cast
    field_simp
  constructor
  · refine ⟨(k : ℕ) • za, ?_⟩
    rw [Shape.toPlane_nsmul, hza, smul_smul, he]
  · refine ⟨(k : ℕ) • zb, ?_⟩
    rw [Shape.toPlane_nsmul, hzb, smul_smul, he]

end AhlbergHoffman.Strict.Roads
