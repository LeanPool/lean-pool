/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Transport

/-! # Change of scale -/
@[expose] public section

namespace FourTranslations
open Set
noncomputable section

variable {a : ℂ} {P Q : Set ℂ} {m n k : ℕ} {A B : ℝ}

theorem turn_mul (a x y z : ℂ) : turn (a * x) (a * y) (a * z) = ‖a‖^2 * turn x y z := by
  rw [turn,← mul_sub,← mul_sub, cross_mul, turn]

theorem mem_mul_triangle (ha : a ≠ 0) (x y z t : ℂ) :
    a * t ∈ triangle (a * x) (a * y) (a * z) ↔ t ∈ triangle x y z := by
  have e : 0 < ‖a‖^2 := pow_pos (norm_pos_iff.mpr ha) _
  simp only [triangle, mem_ofPred_eq, turn_mul, mul_nonneg_iff_of_pos_left e]

/-- Multiply all three vertices by a nonzero complex number. -/
def Face.resize (ha : a ≠ 0) (f : Face) : Face :=
  ⟨a * f.a, a * f.b, a * f.c, by
    rw [turn_mul]
    exact mul_pos (pow_pos (norm_pos_iff.mpr ha) _) f.pos⟩

/-- The image of a planar set under multiplication by a complex scalar. -/
def resize (a : ℂ) (P : Set ℂ) := (fun x => a * x) '' P

theorem mem_resize (ha : a ≠ 0) (x : ℂ) : a * x ∈ FourTranslations.resize a P ↔ x ∈ P :=
  (mul_right_injective₀ ha).mem_set_image

theorem Polygonal.resize (hp : Polygonal P) (ha : a ≠ 0) :
    Polygonal (FourTranslations.resize a P) := by
  obtain ⟨l, ne, rfl⟩ := hp
  refine ⟨l.map (Face.resize ha), by simp [ne], ?_⟩
  ext z
  obtain ⟨x, rfl⟩ := (show Function.Surjective (fun x => a * x) from (Equiv.mulLeft₀ a
    ha).surjective) z
  simp only [mem_resize ha, region, mem_ofPred_eq, List.mem_map, exists_exists_and_eq_and,
    Face.closed, Face.resize, mem_mul_triangle ha]

theorem resize_regular (ha : a ≠ 0) (n : ℕ) (c r : ℂ) :
    FourTranslations.resize a (regular n c r) = regular n (a * c) (a * r) := by
  ext z
  obtain ⟨x, rfl⟩ := (show Function.Surjective (fun x => a * x) from (Equiv.mulLeft₀ a
    ha).surjective) z
  simp only [mem_resize ha, regular, mem_ofPred_eq, radial, mul_assoc, ← mul_add,
    mem_mul_triangle ha]

theorem resize_shift (ha : a ≠ 0) (v : ℂ) (P : Set ℂ) :
    FourTranslations.resize a (shift v P) = shift (a * v) (FourTranslations.resize a P) := by
  ext z
  obtain ⟨x, rfl⟩ := (show Function.Surjective (fun x => a * x) from (Equiv.mulLeft₀ a
    ha).surjective) z
  simp only [shift, mem_resize ha, mem_ofPred_eq,← mul_sub]

theorem Tiles.resize {ι : Type} {U : ι → Set ℂ} (h : Tiles P U) (ha : a ≠ 0) :
    Tiles (FourTranslations.resize a P) (fun i => FourTranslations.resize a (U i)) := by
  constructor
  · intro z
    obtain ⟨x, rfl⟩ := (show Function.Surjective (fun x => a * x) from (Equiv.mulLeft₀ a
      ha).surjective) z
    simp only [mem_resize ha, h.covers]
  intro i j z hi hj
  obtain ⟨x, rfl⟩ := (show Function.Surjective (fun x => a * x) from (Equiv.mulLeft₀ a
    ha).surjective) z
  have e (R : Set ℂ) : FourTranslations.resize a (interior R) = interior (FourTranslations.resize
    a R) :=
    (Homeomorph.mulLeft₀ a ha).image_interior _
  rw [← e, mem_resize ha] at hi hj
  exact h.separate i j x hi hj

theorem Moves.resize (h : Moves P Q k) (ha : a ≠ 0) : Moves (FourTranslations.resize a P)
  (FourTranslations.resize a Q) k := by
  obtain ⟨ι, I, v, U, ne, b, inj, poly, p, q⟩ := h
  refine ⟨ι, I, fun i => a * v i, fun i => FourTranslations.resize a (U i), ne, b,
    (mul_right_injective₀ ha).comp inj,
    fun i => (poly i).resize ha, p.resize ha, ?_⟩
  simpa only [resize_shift ha] using q.resize ha

theorem area_mul (a : ℂ) (n : ℕ) (r : ℂ) : area n (a * r) = ‖a‖^2 * area n r := by
  rw [area_eq, area_eq, norm_mul, mul_pow]; ring

theorem Admits.rescale (h : Admits m n A k) (ha : 0 < A) (hb : 0 < B) :
    Admits m n B k := by
  obtain ⟨c, r, o, t, hr, ht, x, y, g⟩ := h
  let a : ℂ := Real.sqrt (B / A)
  have hpos := div_pos hb ha
  have ne : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have e : ‖a‖^2 = B / A := by
    rw [show a = _ from (rfl : a = (Real.sqrt (B / A) : ℂ)), Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt hpos.le]
  refine ⟨a * c, a * r, a * o, a * t, mul_ne_zero ne hr, mul_ne_zero ne ht, ?_, ?_, ?_⟩
  · rw [area_mul, e, x, div_mul_cancel₀ _ ha.ne']
  · rw [area_mul, e, y, div_mul_cancel₀ _ ha.ne']
  simpa only [resize_regular ne] using g.resize ne

end
end FourTranslations
