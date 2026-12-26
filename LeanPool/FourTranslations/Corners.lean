/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Faces
public import LeanPool.FourTranslations.Trace

/-! # The change of the two - sided jump

Take the difference of the limiting indicators above and below an axis.
Its change along the axis is supported at finitely many wall intersections,
even for overlapping triangles in one region.
-/

@[expose] public section

namespace FourTranslations
open Filter Topology Set
noncomputable section

variable {P Q : Set ℂ} {d x a b : ℂ} {s u : ℝ}

/-- The difference of occupancies on opposite transverse perturbations at a fixed `s`. -/
def jump (P : Set ℂ) (d x : ℂ) (s : ℝ) :=
  hit P x d s 1 - hit P x d s (-1)

/-- The difference of the two directional jumps at a boundary point. -/
def corner (P : Set ℂ) (d x : ℂ) := jump P d x 1 - jump P d x (-1)

open Classical in
theorem hit_face {l : List Face} (hd : d ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) :
    hit (region l) x d s u =
      if ∃ f ∈ l, triangleHit f.a f.b f.c x d s u then 1 else 0 := by
  classical
  simp only [hit, occupied_iff ((region_stable l hd hs hu x).mono fun _ k => k.1)]

/-- The three directed edges of the triangle in cyclic order. -/
def Face.walls (f : Face) : Finset (ℂ × ℂ) := {(f.a, f.b), (f.b, f.c), (f.c, f.a)}

open Classical in
/-- All directed edges occurring in the given triangle list. -/
def walls (l : List Face) := l.toFinset.biUnion Face.walls

theorem walls_ne {l : List Face} (h : (a, b) ∈ walls l) : a ≠ b := by
  classical
  obtain ⟨f, _, v⟩ := Finset.mem_biUnion.mp h
  simp only [Face.walls, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at v
  rcases v with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact first_ne f.pos
  · exact next_ne f.pos
  exact last_ne f.pos

theorem hit_congr {l : List Face} {y : ℂ} {t v : ℝ} (hd : d ≠ 0)
    (hs : s ≠ 0) (hu : u ≠ 0) (ht : t ≠ 0) (hv : v ≠ 0)
    (h : ∀ a b : ℂ, (a, b) ∈ walls l → (leftOf a b x d s u ↔ leftOf a b y d t v)) :
    hit (region l) x d s u = hit (region l) y d t v := by
  classical
  rw [hit_face hd hs hu, hit_face hd ht hv]
  refine if_congr (exists_congr fun f => and_congr_right fun m => ?_) rfl rfl
  have g := fun a b (e : (a, b) ∈ f.walls) =>
    h a b (Finset.mem_biUnion.mpr ⟨f, List.mem_toFinset.mpr m, e⟩)
  exact and_congr (g f.a f.b (by simp [Face.walls]))
    (and_congr (g f.b f.c (by simp [Face.walls])) (g f.c f.a (by simp [Face.walls])))

private def meeting (d : ℂ) (e f : ℂ × ℂ) :=
  {x : ℂ | turn e.1 e.2 x = 0 ∧ cross (e.2 - e.1) d = 0 ∧
    turn f.1 f.2 x = 0 ∧ cross (f.2 - f.1) d ≠ 0}

private theorem unique_meeting {e f : ℂ × ℂ} (ne : e.1 ≠ e.2) :
    (meeting d e f).Subsingleton := by
  classical
  rintro x ⟨h, p, g, t⟩ y ⟨k, _, j, _⟩
  have aux (a b : ℂ) (v : turn a b x = 0) (w : turn a b y = 0) : cross (b - a) (x - y) = 0 := by
    unfold turn at v w
    rw [show x - y = (x - a) - (y - a) by abel, cross_sub, v, w, sub_zero]
  refine Classical.byContradiction fun n => ?_
  have s := common_parallel (sub_ne_zero.mpr n) (aux _ _ g j) (aux _ _ h k)
  rw [cross_comm, neg_eq_zero] at p
  exact t (common_parallel (sub_ne_zero.mpr ne.symm) s p)

theorem Polygonal.finite_corner (hp : Polygonal P) (hd : d ≠ 0) :
    (Function.support (corner P d)).Finite := by
  classical
  obtain ⟨l, _, rfl⟩ := hp
  have fin : (⋃ e ∈ (walls l : Set (ℂ × ℂ)), ⋃ f ∈ (walls l : Set (ℂ × ℂ)),
      meeting d e f).Finite := (walls l).finite_toSet.biUnion fun _ he =>
    (walls l).finite_toSet.biUnion fun _ _ => (unique_meeting (walls_ne he)).finite
  refine fin.subset ?_
  intro x hx
  change corner (region l) d x ≠ 0 at hx
  have a : ∃ e ∈ walls l, turn e.1 e.2 x = 0 ∧ cross (e.2 - e.1) d = 0 := by
    by_contra! miss
    have empty (s : ℝ) (hs : s ≠ 0) : jump (region l) d x s = 0 := by
      apply sub_eq_zero.mpr
      refine hit_congr hd hs one_ne_zero hs (by norm_num) ?_
      intro a b v
      by_cases h : turn a b x = 0
      · have q : cross (b - a) d ≠ 0 := miss _ v h
        simp [leftOf, lead, h, hs, q]
      simp [leftOf, lead, h]
    exact hx (by rw [corner, empty _ one_ne_zero, empty _ (by norm_num), sub_zero])
  have b : ∃ f ∈ walls l, turn f.1 f.2 x = 0 ∧ cross (f.2 - f.1) d ≠ 0 := by
    by_contra! miss
    have same (u : ℝ) (hu : u ≠ 0) :
        hit (region l) x d 1 u = hit (region l) x d (-1) u := by
      refine hit_congr hd one_ne_zero hu (by norm_num) hu ?_
      intro a b v
      by_cases h : turn a b x = 0
      · have q : cross (b - a) d = 0 := miss _ v h
        simp [leftOf, lead, h, q]
      simp [leftOf, lead, h]
    exact hx (by simp only [corner, jump, same 1 one_ne_zero, same (-1) (by norm_num), sub_self])
  obtain ⟨e, he, v, w⟩ := a
  obtain ⟨f, hf, y, z⟩ := b
  exact mem_biUnion he (mem_biUnion hf (show x ∈ meeting d e f from ⟨v, w, y, z⟩))

end
end FourTranslations
