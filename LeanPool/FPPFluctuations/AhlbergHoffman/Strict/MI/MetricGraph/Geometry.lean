/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Interfaces.MI
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Bypass
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Convex.Basic

/-!
# Intersections of embedded lattice edges

Distinct closed grid edges intersect only at their endpoints. This geometric
fact applies to the literal positions used by the reviewed metric graph.
-/

@[expose] public noncomputable section

open Set
open scoped NNReal

namespace AhlbergHoffman.Strict.MetricGraph

theorem eq_toPlane_iff (x : Plane) (u : ℤ × ℤ) :
    x = toPlane u ↔ x 0 = (u.1 : ℝ) ∧ x 1 = (u.2 : ℝ) := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    apply (Convex.eq_iff _ _).2
    simpa [toPlane] using And.intro h0 h1

theorem mem_horizontal_segment (x : Plane) (u : ℤ × ℤ) :
    x ∈ segment ℝ (toPlane u) (toPlane (u + (1, 0))) ↔
      (u.1 : ℝ) ≤ x 0 ∧ x 0 ≤ (u.1 : ℝ) + 1 ∧ x 1 = (u.2 : ℝ) := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, toPlane, Prod.fst_add, Prod.snd_add,
      Int.cast_add, Int.cast_one, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero]
    constructor
    · nlinarith only [ht0]
    constructor
    · nlinarith only [ht1]
    · ring
  · rintro ⟨h0, h1, h2⟩
    refine ⟨x 0 - (u.1 : ℝ), ⟨by linarith only [h0], by linarith only [h1]⟩, ?_⟩
    apply (Convex.eq_iff _ _).2
    simp only [PiLp.add_apply, PiLp.smul_apply, toPlane, Prod.fst_add, Prod.snd_add,
      Int.cast_add, Int.cast_one, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero]
    constructor
    · ring
    · rw [h2]; ring

theorem mem_vertical_segment (x : Plane) (u : ℤ × ℤ) :
    x ∈ segment ℝ (toPlane u) (toPlane (u + (0, 1))) ↔
      (u.2 : ℝ) ≤ x 1 ∧ x 1 ≤ (u.2 : ℝ) + 1 ∧ x 0 = (u.1 : ℝ) := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, toPlane, Prod.fst_add, Prod.snd_add,
      Int.cast_add, Int.cast_one, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero]
    constructor
    · nlinarith only [ht0]
    constructor
    · nlinarith only [ht1]
    · ring
  · rintro ⟨h0, h1, h2⟩
    refine ⟨x 1 - (u.2 : ℝ), ⟨by linarith only [h0], by linarith only [h1]⟩, ?_⟩
    apply (Convex.eq_iff _ _).2
    simp only [PiLp.add_apply, PiLp.smul_apply, toPlane, Prod.fst_add, Prod.snd_add,
      Int.cast_add, Int.cast_one, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero]
    constructor
    · rw [h2]; ring
    · ring

theorem integer_interval_unique {a b : ℤ} {x : ℝ}
    (ha0 : (a : ℝ) < x) (ha1 : x < (a : ℝ) + 1)
    (hb0 : (b : ℝ) ≤ x) (hb1 : x ≤ (b : ℝ) + 1) : a = b := by
  by_contra h
  rcases lt_or_gt_of_ne h with hab | hab
  · have h : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
    linarith only [ha1, hb0, h]
  · have h : (b : ℝ) + 1 ≤ a := by exact_mod_cast (show b + 1 ≤ a by omega)
    linarith only [ha0, hb1, h]

theorem integer_not_in_open_unit {a b : ℤ} (h0 : (a : ℝ) < b)
    (h1 : (b : ℝ) < (a : ℝ) + 1) : False := by
  have ha : a < b := by exact_mod_cast h0
  have hb : b < a + 1 := by exact_mod_cast h1
  omega

/-- Normalize an unoriented grid edge to a positive coordinate direction. -/
theorem normalize_edge {u v : ℤ × ℤ} (h : grid.Adj u v) :
    ∃ a b : ℤ × ℤ, ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ∧
      (b = a + (1, 0) ∨ b = a + (0, 1)) := by
  rw [grid, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · exact ⟨u, v, Or.inl ⟨rfl, rfl⟩, h⟩
  · exact ⟨v, u, Or.inr ⟨rfl, rfl⟩, h⟩

theorem horizontal_interior_unique {x : Plane} {u a b : ℤ × ℤ}
    (hx : x ∈ segment ℝ (toPlane u) (toPlane (u + (1, 0))))
    (h0 : x ≠ toPlane u) (h1 : x ≠ toPlane (u + (1, 0)))
    (hab : b = a + (1, 0) ∨ b = a + (0, 1))
    (hy : x ∈ segment ℝ (toPlane a) (toPlane b)) :
    a = u ∧ b = u + (1, 0) := by
  obtain ⟨hx0, hx1, hx2⟩ := (mem_horizontal_segment x u).1 hx
  have hx0' : (u.1 : ℝ) < x 0 := hx0.lt_of_ne fun heq =>
    h0 ((eq_toPlane_iff x u).2 ⟨heq.symm, hx2⟩)
  have hx1' : x 0 < (u.1 : ℝ) + 1 := hx1.lt_of_ne fun heq => h1
    ((eq_toPlane_iff x (u + (1, 0))).2 ⟨by simpa using heq, by simpa using hx2⟩)
  rcases hab with rfl | rfl
  · obtain ⟨hy0, hy1, hy2⟩ := (mem_horizontal_segment x a).1 hy
    have ha0 : u.1 = a.1 := integer_interval_unique hx0' hx1' hy0 hy1
    have ha1 : u.2 = a.2 := by
      have he : (u.2 : ℝ) = (a.2 : ℝ) := hx2.symm.trans hy2
      exact_mod_cast he
    have hau : a = u := Prod.ext ha0.symm ha1.symm
    exact ⟨hau, by rw [hau]⟩
  · obtain ⟨_, _, hy0⟩ := (mem_vertical_segment x a).1 hy
    exact False.elim (integer_not_in_open_unit (hy0 ▸ hx0') (hy0 ▸ hx1'))

theorem vertical_interior_unique {x : Plane} {u a b : ℤ × ℤ}
    (hx : x ∈ segment ℝ (toPlane u) (toPlane (u + (0, 1))))
    (h0 : x ≠ toPlane u) (h1 : x ≠ toPlane (u + (0, 1)))
    (hab : b = a + (1, 0) ∨ b = a + (0, 1))
    (hy : x ∈ segment ℝ (toPlane a) (toPlane b)) :
    a = u ∧ b = u + (0, 1) := by
  obtain ⟨hx0, hx1, hx2⟩ := (mem_vertical_segment x u).1 hx
  have hx0' : (u.2 : ℝ) < x 1 := hx0.lt_of_ne fun heq =>
    h0 ((eq_toPlane_iff x u).2 ⟨hx2, heq.symm⟩)
  have hx1' : x 1 < (u.2 : ℝ) + 1 := hx1.lt_of_ne fun heq => h1
    ((eq_toPlane_iff x (u + (0, 1))).2 ⟨by simpa using hx2, by simpa using heq⟩)
  rcases hab with rfl | rfl
  · obtain ⟨_, _, hy0⟩ := (mem_horizontal_segment x a).1 hy
    exact False.elim (integer_not_in_open_unit (hy0 ▸ hx0') (hy0 ▸ hx1'))
  · obtain ⟨hy0, hy1, hy2⟩ := (mem_vertical_segment x a).1 hy
    have ha1 : u.2 = a.2 := integer_interval_unique hx0' hx1' hy0 hy1
    have ha0 : u.1 = a.1 := by
      have he : (u.1 : ℝ) = (a.1 : ℝ) := hx2.symm.trans hy2
      exact_mod_cast he
    have hau : a = u := Prod.ext ha0.symm ha1.symm
    exact ⟨hau, by rw [hau]⟩

/-- A nonendpoint of an embedded grid edge lies on no other grid edge. -/
theorem edge_eq_of_interior {x : Plane} {u v a b : ℤ × ℤ}
    (huv : grid.Adj u v) (hab : grid.Adj a b)
    (hx : x ∈ segment ℝ (toPlane u) (toPlane v))
    (hy : x ∈ segment ℝ (toPlane a) (toPlane b))
    (h0 : x ≠ toPlane u) (h1 : x ≠ toPlane v) : s(u, v) = s(a, b) := by
  obtain ⟨u', v', huv', hdir⟩ := normalize_edge huv
  obtain ⟨a', b', hab', hdir'⟩ := normalize_edge hab
  have hx' : x ∈ segment ℝ (toPlane u') (toPlane v') := by
    rcases huv' with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simpa only [hu, hv] using hx
    · simpa only [hu, hv, segment_symm ℝ (toPlane v') (toPlane u')] using hx
  have hy' : x ∈ segment ℝ (toPlane a') (toPlane b') := by
    rcases hab' with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simpa only [ha, hb] using hy
    · simpa only [ha, hb, segment_symm ℝ (toPlane b') (toPlane a')] using hy
  have h0' : x ≠ toPlane u' := by
    rcases huv' with ⟨hu, _⟩ | ⟨_, hv⟩
    · simpa only [hu] using h0
    · simpa only [hv] using h1
  have h1' : x ≠ toPlane v' := by
    rcases huv' with ⟨_, hv⟩ | ⟨hu, _⟩
    · simpa only [hv] using h1
    · simpa only [hu] using h0
  have heq : a' = u' ∧ b' = v' := by
    rcases hdir with he | he
    · rw [he] at hx' h1' ⊢
      exact horizontal_interior_unique hx' h0' h1' hdir' hy'
    · rw [he] at hx' h1' ⊢
      exact vertical_interior_unique hx' h0' h1' hdir' hy'
  have he1 : s(u, v) = s(u', v') := by
    rcases huv' with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hu, hv]
    · rw [hu, hv]; exact Sym2.eq_swap
  have he2 : s(a, b) = s(a', b') := by
    rcases hab' with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb]; exact Sym2.eq_swap
  rw [he1, he2, heq.1, heq.2]

/-- An embedded lattice vertex on a unit lattice edge is one of its endpoints. -/
theorem vertex_mem_segment_iff {u v z : ℤ × ℤ} (huv : grid.Adj u v) :
    toPlane z ∈ segment ℝ (toPlane u) (toPlane v) ↔ z = u ∨ z = v := by
  constructor
  · intro hz
    obtain ⟨a, b, hab, hdir⟩ := normalize_edge huv
    have hz' : toPlane z ∈ segment ℝ (toPlane a) (toPlane b) := by
      rcases hab with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · simpa only [hu, hv] using hz
      · simpa only [hu, hv, segment_symm ℝ (toPlane b) (toPlane a)] using hz
    have heq : z = a ∨ z = b := by
      rcases hdir with hb | hb
      · rw [hb] at hz' ⊢
        obtain ⟨h0, h1, h2⟩ := (mem_horizontal_segment (toPlane z) a).1 hz'
        change (a.1 : ℝ) ≤ (z.1 : ℝ) at h0
        change (z.1 : ℝ) ≤ (a.1 : ℝ) + 1 at h1
        change (z.2 : ℝ) = (a.2 : ℝ) at h2
        have h0' : a.1 ≤ z.1 := by exact_mod_cast h0
        have h1' : z.1 ≤ a.1 + 1 := by exact_mod_cast h1
        have h2' : z.2 = a.2 := by exact_mod_cast h2
        have h : z.1 = a.1 ∨ z.1 = a.1 + 1 := by omega
        rcases h with h | h
        · exact Or.inl (Prod.ext h h2')
        · exact Or.inr (Prod.ext h (by simpa using h2'))
      · rw [hb] at hz' ⊢
        obtain ⟨h0, h1, h2⟩ := (mem_vertical_segment (toPlane z) a).1 hz'
        change (a.2 : ℝ) ≤ (z.2 : ℝ) at h0
        change (z.2 : ℝ) ≤ (a.2 : ℝ) + 1 at h1
        change (z.1 : ℝ) = (a.1 : ℝ) at h2
        have h0' : a.2 ≤ z.2 := by exact_mod_cast h0
        have h1' : z.2 ≤ a.2 + 1 := by exact_mod_cast h1
        have h2' : z.1 = a.1 := by exact_mod_cast h2
        have h : z.2 = a.2 ∨ z.2 = a.2 + 1 := by omega
        rcases h with h | h
        · exact Or.inl (Prod.ext h2' h)
        · exact Or.inr (Prod.ext (by simpa using h2') h)
    rcases hab with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simpa only [hu, hv] using heq
    · simpa only [hu, hv, or_comm] using heq
  · rintro (rfl | rfl)
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

end AhlbergHoffman.Strict.MetricGraph
