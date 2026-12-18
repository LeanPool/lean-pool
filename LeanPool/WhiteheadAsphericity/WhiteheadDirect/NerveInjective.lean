/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveCharts

/-!
# Uniqueness of open cells in the geometric nerve

At an interior parameter all barycentric weights of the simplex are
positive. Hence its vertices are contained in those of any other
simplex representing that point. The strict colour ordering fixes
their order when the dimensions agree.
-/

@[expose] public section

open Set Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Nerve

variable {X : Type*} {ι J : Type} [Fintype ι] [LinearOrder J]
    (V : ι → Set X) (ne : ∀ i, (V i).Nonempty)

theorem vertex_support (i k : ι) : (vertex V ne i).val k ≠ 0 ↔ k = i := by
  classical
  simp [vertex_val]

theorem vertex_inj : Function.Injective (vertex V ne) := by
  intro i j h
  have hi := (vertex_support V ne i i).mpr rfl
  rw [h] at hi
  exact (vertex_support V ne j i).mp hi

variable {V} {φ : ι → J}

omit [Fintype ι] in
private theorem edge_ne (e : Edge V φ) : e.val.1 ≠ e.val.2 :=
  fun h => e.property.1.ne (congrArg φ h)

theorem line_left (e : Edge V φ) (t : I) : (line e t).val e.val.1 = 1 - (t : ℝ) := by
  classical
  simp [line_val, edge_ne e]

theorem line_right (e : Edge V φ) (t : I) : (line e t).val e.val.2 = (t : ℝ) := by
  classical
  simp [line_val, (edge_ne e).symm]

theorem line_subset (e : Edge V φ) (t : I) (k : ι) (h : (line e t).val k ≠ 0) :
    k = e.val.1 ∨ k = e.val.2 := by
  classical
  by_contra hn
  exact h (by simp [line_val, (not_or.mp hn).1, (not_or.mp hn).2])

theorem line_support (e : Edge V φ) (t : I) (ht0 : t ≠ 0) (ht1 : t ≠ 1) (k : ι) :
    (line e t).val k ≠ 0 ↔ k = e.val.1 ∨ k = e.val.2 := by
  refine ⟨line_subset e t k, ?_⟩
  rintro (rfl|rfl)
  · rw [line_left]
    exact (sub_pos.mpr (show (t : ℝ) < 1 from unitInterval.lt_one_iff_ne_one.mpr ht1)).ne'
  · rw [line_right]
    exact (show (0 : ℝ) < t from unitInterval.pos_iff_ne_zero.mpr ht0).ne'

theorem tri_first (a : Face V φ) (z : Disk 2) :
    (tri a z).val a.val.1 = 1 - Triangle.b z - Triangle.c z := by
  classical
  have ab : a.val.1 ≠ a.val.2.1 := edge_ne a.ab
  have ac : a.val.1 ≠ a.val.2.2 := edge_ne a.ac
  simp [tri_val, ab, ac]

theorem tri_second (a : Face V φ) (z : Disk 2) :
    (tri a z).val a.val.2.1 = Triangle.b z := by
  classical
  have ba : a.val.2.1 ≠ a.val.1 := (edge_ne a.ab).symm
  have bc : a.val.2.1 ≠ a.val.2.2 := edge_ne a.bc
  simp [tri_val, ba, bc]

theorem tri_third (a : Face V φ) (z : Disk 2) :
    (tri a z).val a.val.2.2 = Triangle.c z := by
  classical
  have ca : a.val.2.2 ≠ a.val.1 := (edge_ne a.ac).symm
  have cb : a.val.2.2 ≠ a.val.2.1 := (edge_ne a.bc).symm
  simp [tri_val, ca, cb]

theorem tri_subset (a : Face V φ) (z : Disk 2) (k : ι) (h : (tri a z).val k ≠ 0) :
    k = a.val.1 ∨ k = a.val.2.1 ∨ k = a.val.2.2 := by
  classical
  by_contra hn
  push Not at hn
  exact h (by simp [tri_val, hn.1, hn.2.1, hn.2.2])

theorem tri_support (a : Face V φ) (z : Disk 2) (hz : ‖z.val‖ < 1) (k : ι) :
    (tri a z).val k ≠ 0 ↔ k = a.val.1 ∨ k = a.val.2.1 ∨ k = a.val.2.2 := by
  obtain ⟨hb, hc, h⟩ := (Triangle.interior z).mp hz
  refine ⟨tri_subset a z k, ?_⟩
  rintro (rfl|rfl|rfl)
  · rw [tri_first]
    linarith
  · rw [tri_second]
    exact hb.ne'
  · rw [tri_third]
    exact hc.ne'

omit [Fintype ι] in
private theorem pair_order {a b d e : ι} (ab : φ a < φ b) (de : φ d < φ e)
    (ha : a = d ∨ a = e) (hb : b = d ∨ b = e) : a = d ∧ b = e := by
  grind

omit [Fintype ι] in
private theorem triple_order {a b c d e f : ι} (ab : φ a < φ b) (bc : φ b < φ c)
    (de : φ d < φ e) (ef : φ e < φ f)
    (ha : a = d ∨ a = e ∨ a = f) (hb : b = d ∨ b = e ∨ b = f)
    (hc : c = d ∨ c = e ∨ c = f) : a = d ∧ b = e ∧ c = f := by
  grind

omit [Fintype ι] in
private theorem triple_pair {a b c d e : ι} (ab : φ a < φ b) (bc : φ b < φ c)
    (ha : a = d ∨ a = e) (hb : b = d ∨ b = e) (hc : c = d ∨ c = e) : False := by
  grind

theorem line_inj (e f : Edge V φ) (s t : I) (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (he : line e s = line f t) : e = f ∧ s = t := by
  have sub (k : ι) (h : k = e.val.1 ∨ k = e.val.2) : k = f.val.1 ∨ k = f.val.2 := by
    apply line_subset f t k
    rw [← he]
    exact (line_support e s hs0 hs1 k).mpr h
  obtain ⟨hl, hr⟩ := pair_order e.property.1 f.property.1
    (sub _ (.inl rfl)) (sub _ (.inr rfl))
  obtain rfl : e = f := Subtype.ext (Prod.ext hl hr)
  refine ⟨rfl, Subtype.ext ?_⟩
  rw [← line_right e s, ← line_right e t, he]

theorem tri_inj (a d : Face V φ) (z w : Disk 2) (hz : ‖z.val‖ < 1)
    (he : tri a z = tri d w) : a = d ∧ z = w := by
  have sub (k : ι) (h : k = a.val.1 ∨ k = a.val.2.1 ∨ k = a.val.2.2) :
      k = d.val.1 ∨ k = d.val.2.1 ∨ k = d.val.2.2 := by
    apply tri_subset d w k
    rw [← he]
    exact (tri_support a z hz k).mpr h
  obtain ⟨ha, hb, hc⟩ := triple_order a.property.1 a.property.2.1 d.property.1 d.property.2.1
    (sub _ (.inl rfl)) (sub _ (.inr (.inl rfl))) (sub _ (.inr (.inr rfl)))
  obtain rfl : a = d := Subtype.ext (Prod.ext ha (Prod.ext hb hc))
  refine ⟨rfl, Triangle.inj hz ?_ ?_⟩
  · rw [← tri_second a z, ← tri_second a w, he]
  · rw [← tri_third a z, ← tri_third a w, he]

theorem line_ne_vertex (e : Edge V φ) (s : I) (hs0 : s ≠ 0) (hs1 : s ≠ 1) (i : ι) :
    line e s ≠ vertex V ne i := by
  intro he
  have sub (k : ι) (h : k = e.val.1 ∨ k = e.val.2) : k = i := by
    apply (vertex_support V ne i k).mp
    rw [← he]
    exact (line_support e s hs0 hs1 k).mpr h
  exact edge_ne e ((sub _ (.inl rfl)).trans (sub _ (.inr rfl)).symm)

theorem tri_ne_vertex (a : Face V φ) (z : Disk 2) (hz : ‖z.val‖ < 1) (i : ι) :
    tri a z ≠ vertex V ne i := by
  intro he
  have sub (k : ι) (h : k = a.val.1 ∨ k = a.val.2.1 ∨ k = a.val.2.2) : k = i := by
    apply (vertex_support V ne i k).mp
    rw [← he]
    exact (tri_support a z hz k).mpr h
  exact edge_ne a.ab ((sub _ (.inl rfl)).trans (sub _ (.inr (.inl rfl))).symm)

theorem tri_ne_line (a : Face V φ) (z : Disk 2) (hz : ‖z.val‖ < 1)
    (e : Edge V φ) (t : I) : tri a z ≠ line e t := by
  intro he
  have sub (k : ι) (h : k = a.val.1 ∨ k = a.val.2.1 ∨ k = a.val.2.2) :
      k = e.val.1 ∨ k = e.val.2 := by
    apply line_subset e t k
    rw [← he]
    exact (tri_support a z hz k).mpr h
  exact triple_pair a.property.1 a.property.2.1
    (sub _ (.inl rfl)) (sub _ (.inr (.inl rfl))) (sub _ (.inr (.inr rfl)))

end WhiteheadDirect.Nerve
