/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Overlap

/-! # Cutting a triangle off: the new edges

`peelW W v w z` is the set of edges after the triangle `v w z` with the edge `v → w` is cut off. The
edge `v → w` goes; of the other two sides `w → z` and `z → v`, each one goes if it is an edge, and
otherwise its reverse becomes an edge. The number of edges below a point falls by 1 inside the
triangle and stays the same elsewhere (`Ear.wind_peel`). -/

@[expose] public section

open Filter Topology

namespace VertexGuards

variable {V : Type*} [Fintype V] [DecidableEq V] {p : V → Pt} {W : Finset (V × V)}

/-- the three sides of a triangle -/
def triW (v w z : V) : Finset (V × V) := {(v, w), (w, z), (z, v)}

/-- The remaining boundary after peeling off the triangle with vertices `v, w, z`. -/
def peelW (W : Finset (V × V)) (v w z : V) : Finset (V × V) :=
  (W \ triW v w z) ∪ ({(z, w), (v, z)} : Finset (V × V)).filter fun e => (e.2, e.1) ∉ W

omit [Fintype V] in
theorem mem_peelW {v w z a b : V} : (a, b) ∈ peelW W v w z ↔
    ((a, b) ∈ W ∧ (a, b) ≠ (v, w) ∧ (a, b) ≠ (w, z) ∧ (a, b) ≠ (z, v)) ∨
    ((a, b) = (z, w) ∧ (w, z) ∉ W) ∨ ((a, b) = (v, z) ∧ (z, v) ∉ W) := by
  simp only [peelW, triW, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_singleton,
    Finset.mem_filter, not_or]
  constructor
  · rintro (h | ⟨h | h, h'⟩)
    · exact .inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact .inr (.inl ⟨rfl, h'⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact .inr (.inr ⟨rfl, h'⟩)
  · rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩)
    · exact .inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact .inr ⟨.inl rfl, h'⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact .inr ⟨.inr rfl, h'⟩

/-- the number of edges below a point, as a sum over the edges -/
theorem wind_ind (p : V → Pt) (W : Finset (V × V)) (x : Pt) :
    wind p (ind W) x = ∑ e ∈ W, (cr (p e.1) (p e.2) x : ℚ) := by
  rw [wind, ← Finset.sum_product']
  simp only [ind, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext e; simp

omit [DecidableEq V] in
theorem wind_congr {c c' : V → V → ℚ} (h : ∀ a b, net c a b = net c' a b) (x : Pt) :
    wind p c x = wind p c' x := by
  have h1 := two_wind (p := p) c x
  have h2 := two_wind (p := p) c' x
  simp only [h] at h1
  linarith

theorem wind_triW {v w z : V} (h1 : v ≠ w) (h2 : w ≠ z) (h3 : z ≠ v) (x : Pt) :
    wind p (ind (triW v w z)) x = cr3 (p v) (p w) (p z) x := by
  rw [wind_ind, triW, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, cr3]
  · push_cast; ring
  · simp [h2]
  · simp [h1, h3.symm]

/-- a side of a counterclockwise triangle inside the region is not an edge in the reverse direction
-/
theorem Rim.no_rev (h : Rim p W) {a b c : V} (hD : 0 < ccw (p a) (p b) (p c))
    (one : ∀ᶠ y in Al, InTri (p a) (p b) (p c) y → wind p (ind W) y = 1) : (b, a) ∉ W := by
  intro hba
  have hm : (1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b ∈ openSegment ℝ (p a) (p b) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have h1 := (h.sides hba (by rwa [openSegment_symm])).2
  have n1 : (GmL (p a) (p b) ((1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b)).NeBot :=
    gmL_neBot (ne_of_ccw hD.ne').1 (ccw_seg (openSegment_subset_segment _ _ _ hm)).ge
  have h2 : ∀ᶠ y in GmL (p a) (p b) ((1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b), InTri (p a) (p b) (p
    c) y :=
    mem_inf_of_left (inTri_side hD hm)
  obtain ⟨y, e1, e2, e3⟩ := (h1.and (h2.and (one.filter_mono inf_le_right))).exists
  rw [e3 e2] at e1
  exact one_ne_zero e1

namespace Ear

variable {v w z : V}

theorem ne (E : Ear p W v w z) : v ≠ w ∧ w ≠ z ∧ z ≠ v := by
  have h := ne_of_ccw E.pos.ne'
  exact ⟨fun e => h.1 (by rw [e]), fun e => h.2.1 (by rw [e]), fun e => h.2.2 (by rw [e])⟩

omit [Fintype V] [DecidableEq V] in
theorem _root_.VertexGuards.inTri_rot {p q r x : Pt} : InTri q r p x ↔ InTri p q r x :=
  ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => h.rot⟩

theorem zw (h : Rim p W) (E : Ear p W v w z) : (z, w) ∉ W :=
  h.no_rev (c := v) (by rw [ccw_rot]; exact E.pos) (by simpa only [inTri_rot] using E.one)

theorem vz (h : Rim p W) (E : Ear p W v w z) : (v, z) ∉ W :=
  h.no_rev (c := w) (by rw [ccw_rot']; exact E.pos) (by
    filter_upwards [E.one] with y hy hy'
    exact hy hy'.rot)

/-- the edges, each minus its reverse, before and after -/
theorem net_peel (h : Rim p W) (E : Ear p W v w z) (a b : V) :
    net (ind (peelW W v w z)) a b = net (ind W) a b - net (ind (triW v w z)) a b := by
  obtain ⟨h1, h2, h3⟩ := E.ne
  have k1 := E.mem
  have k2 := h.asym _ _ k1
  have k3 := E.zw h
  have k4 := E.vz h
  have hm : ∀ a b, ind (peelW W v w z) a b = if ((a, b) ∈ W ∧ (a, b) ≠ (v, w) ∧ (a, b) ≠ (w, z) ∧
    (a, b) ≠ (z, v)) ∨
    ((a, b) = (z, w) ∧ (w, z) ∉ W) ∨ ((a, b) = (v, z) ∧ (z, v) ∉ W) then 1 else 0 := by
    intro a b; simp only [ind, mem_peelW]
  simp only [net, hm]
  simp only [ind, triW, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, ne_eq]
  by_cases a1 : a = v <;> by_cases a2 : a = w <;> by_cases a3 : a = z <;>
    by_cases b1 : b = v <;> by_cases b2 : b = w <;> by_cases b3 : b = z <;>
    (try subst a1) <;> (try subst a2) <;> (try subst a3) <;>
    (try subst b1) <;> (try subst b2) <;> (try subst b3) <;>
    first
    | (exfalso; first | exact h1 rfl | exact h2 rfl | exact h3 rfl)
    | (simp_all; done)
    | (simp_all; split_ifs <;> simp_all)

theorem wind_peel (h : Rim p W) (E : Ear p W v w z) (x : Pt) :
    wind p (ind (peelW W v w z)) x = wind p (ind W) x - cr3 (p v) (p w) (p z) x := by
  obtain ⟨h1, h2, h3⟩ := E.ne
  rw [← wind_triW h1 h2 h3, ← wind_sub]
  refine wind_congr (fun a b => ?_) x
  rw [E.net_peel h]; simp only [net]; ring

end Ear

end VertexGuards
