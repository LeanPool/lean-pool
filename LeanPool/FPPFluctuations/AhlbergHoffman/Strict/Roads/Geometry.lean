/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.RoadGeometry
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Interfaces.MI
import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Convex.Basic

/-! # Face-cone identities for the road geometry

The frame has the ordinary Pi
sup norm as its target. Both road directions remain in the supporting cone.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.Roads

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- Road direction with first frame coordinate one and second coordinate equal to the shear. -/
def directionA (g : RoadGeometry f) : Plane :=
  g.frame.symm (Pi.single 0 1) + (g.s : ℝ) • g.frame.symm (Pi.single 1 1)

/-- Road direction with second frame coordinate one and first coordinate equal to the shear. -/
def directionB (g : RoadGeometry f) : Plane :=
  g.frame.symm (Pi.single 1 1) + (g.s : ℝ) • g.frame.symm (Pi.single 0 1)

theorem face_form_endpoints (f : FlatFace μ) : f.h f.a = 1 ∧ f.h f.b = 1 := by
  have ha : f.a ∈ {x | μ.val x ≤ 1 ∧ f.h x = 1} := by
    rw [f.contact_eq]
    exact left_mem_segment ℝ _ _
  have hb : f.b ∈ {x | μ.val x ≤ 1 ∧ f.h x = 1} := by
    rw [f.contact_eq]
    exact right_mem_segment ℝ _ _
  exact ⟨ha.2, hb.2⟩

theorem norm_eq_form_of_in_cone {x : Plane}
    (hx : ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ x = α • f.a + β • f.b) : μ.val x = f.h x := by
  obtain ⟨α, β, hα, hβ, rfl⟩ := hx
  have hh := face_form_endpoints f
  apply le_antisymm ?_ (f.dominated _)
  calc
    _ ≤ μ.val (α • f.a) + μ.val (β • f.b) := map_add_le_add _ _ _
    _ = α + β := by
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg hα,
        Real.norm_of_nonneg hβ, f.norm_a, f.norm_b, mul_one, mul_one]
    _ = _ := by rw [map_add, map_smul, map_smul, hh.1, hh.2]; simp only [smul_eq_mul, mul_one]

theorem in_cone_add_smul {x y : Plane}
    (hx : ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ x = α • f.a + β • f.b)
    (hy : ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ y = α • f.a + β • f.b)
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ x + s • y = α • f.a + β • f.b := by
  obtain ⟨α, β, hα, hβ, rfl⟩ := hx
  obtain ⟨γ, δ, hγ, hδ, rfl⟩ := hy
  refine ⟨α + s * γ, β + s * δ, by positivity, by positivity, ?_⟩
  module

theorem norm_directionA (g : RoadGeometry f) : μ.val (directionA g) = f.h (directionA g) :=
  norm_eq_form_of_in_cone (in_cone_add_smul (g.in_cone 0) (g.in_cone 1)
    (by exact_mod_cast g.s_pos.le))

theorem norm_directionB (g : RoadGeometry f) : μ.val (directionB g) = f.h (directionB g) :=
  norm_eq_form_of_in_cone (in_cone_add_smul (g.in_cone 1) (g.in_cone 0)
    (by exact_mod_cast g.s_pos.le))

theorem frame_directionA (g : RoadGeometry f) :
    g.frame (directionA g) = Pi.single 0 1 + (g.s : ℝ) • Pi.single 1 1 := by
  rw [directionA, map_add, map_smul, g.frame.apply_symm_apply, g.frame.apply_symm_apply]

theorem frame_directionB (g : RoadGeometry f) :
    g.frame (directionB g) = Pi.single 1 1 + (g.s : ℝ) • Pi.single 0 1 := by
  rw [directionB, map_add, map_smul, g.frame.apply_symm_apply, g.frame.apply_symm_apply]

theorem directionA_ne_zero (g : RoadGeometry f) : directionA g ≠ 0 := by
  intro he
  have hh := congrArg (fun x : Plane => g.frame x 0) he
  rw [frame_directionA, map_zero] at hh
  norm_num at hh

theorem directionB_ne_zero (g : RoadGeometry f) : directionB g ≠ 0 := by
  intro he
  have hh := congrArg (fun x : Plane => g.frame x 1) he
  rw [frame_directionB, map_zero] at hh
  norm_num at hh

theorem rational_directionA (g : RoadGeometry f) (i : Fin 2) :
    ∃ q : ℚ, directionA g i = (q : ℝ) := by
  obtain ⟨a, ha⟩ := g.rational_basis 0 i
  obtain ⟨b, hb⟩ := g.rational_basis 1 i
  refine ⟨a + g.s * b, ?_⟩
  simp only [directionA, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha, hb, Rat.cast_add,
    Rat.cast_mul]

theorem rational_directionB (g : RoadGeometry f) (i : Fin 2) :
    ∃ q : ℚ, directionB g i = (q : ℝ) := by
  obtain ⟨a, ha⟩ := g.rational_basis 1 i
  obtain ⟨b, hb⟩ := g.rational_basis 0 i
  refine ⟨a + g.s * b, ?_⟩
  simp only [directionB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha, hb, Rat.cast_add,
    Rat.cast_mul]

theorem norm_frame_directionA_le_one (g : RoadGeometry f) : ‖g.frame (directionA g)‖ ≤ 1 := by
  have hs0 : (0 : ℝ) ≤ g.s := by exact_mod_cast g.s_pos.le
  have hs1 : (g.s : ℝ) ≤ 1 := by exact_mod_cast (g.s_lt.le.trans (by norm_num : (1 / 4 : ℚ) ≤ 1))
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
  intro i
  rw [frame_directionA]
  fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  · norm_num
  · norm_num [Real.norm_of_nonneg hs0]
    rw [← Rat.norm_cast_real, Real.norm_of_nonneg hs0]
    exact hs1

theorem norm_frame_directionB_le_one (g : RoadGeometry f) : ‖g.frame (directionB g)‖ ≤ 1 := by
  have hs0 : (0 : ℝ) ≤ g.s := by exact_mod_cast g.s_pos.le
  have hs1 : (g.s : ℝ) ≤ 1 := by exact_mod_cast (g.s_lt.le.trans (by norm_num : (1 / 4 : ℚ) ≤ 1))
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
  intro i
  rw [frame_directionB]
  fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  · norm_num [Real.norm_of_nonneg hs0]
    rw [← Rat.norm_cast_real, Real.norm_of_nonneg hs0]
    exact hs1
  · norm_num

end AhlbergHoffman.Strict.Roads
