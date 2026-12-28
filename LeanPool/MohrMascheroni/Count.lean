/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.MohrMascheroni.Napoleon
import Mathlib.Tactic.LinearCombination

/-!
# Counting the circles of a construction

`Drawn S Γ n L` says that the list `L` holds the circles `Γ`, given at the start with the points of
`S`, and `n` circles drawn after them. Each circle drawn has a point already constructed for centre
and the distance of two different ones for radius, so the compass may keep its opening: a lower
bound for this compass is one for the compass that closes.
-/

@[expose] public section

open Complex

namespace MohrMascheroni

/-- A circle, by its centre and its radius. -/
structure Circle where
  /-- The centre. -/
  center : ℂ
  /-- The radius. -/
  radius : ℝ

/-- The point `z` is on the circle. -/
def Circle.Through (c : Circle) (z : ℂ) : Prop := dist z c.center = c.radius

/-- The points of `S` and the intersections of the circles of the list `L`. -/
def points (S : Set ℂ) (L : List Circle) : Set ℂ :=
  {z | z ∈ S ∨ ∃ c ∈ L, ∃ d ∈ L, c.center ≠ d.center ∧ c.Through z ∧ d.Through z}

/-- `L` is the list of the circles `Γ` and of `n` circles drawn one after the other from the points
constructed before each of them. -/
inductive Drawn (S : Set ℂ) (Γ : List Circle) : ℕ → List Circle → Prop
  /-- Nothing is drawn yet. -/
  | start : Drawn S Γ 0 Γ
  /-- One more circle. -/
  | draw {n : ℕ} {L : List Circle} {p d e : ℂ} : Drawn S Γ n L → p ∈ points S L →
      d ∈ points S L → e ∈ points S L → d ≠ e → Drawn S Γ (n + 1) (⟨p, dist d e⟩ :: L)

/-- The point `z` can be constructed from `S` and the circles `Γ` with `n` more circles. -/
def ConstructibleIn (S : Set ℂ) (Γ : List Circle) (n : ℕ) (z : ℂ) : Prop :=
  ∃ L, Drawn S Γ n L ∧ z ∈ points S L

variable {S : Set ℂ} {Γ L : List Circle} {n : ℕ} {z : ℂ}

theorem points_mono {L' : List Circle} (h : ∀ c ∈ L, c ∈ L') : points S L ⊆ points S L' := by
  rintro z (hz | ⟨c, hc, d, hd, h1⟩)
  · exact Or.inl hz
  · exact Or.inr ⟨c, h c hc, d, h d hd, h1⟩

theorem points_subset_cons (c : Circle) : points S L ⊆ points S (c :: L) :=
  points_mono fun _ ↦ List.mem_cons_of_mem c

/-- A new point is on the new circle and on an older one. -/
theorem mem_points_cons {c : Circle} (h : z ∈ points S (c :: L)) :
    z ∈ points S L ∨ ∃ d ∈ L, d.center ≠ c.center ∧ d.Through z ∧ c.Through z := by
  rcases h with h | ⟨a, ha, b, hb, hab, h1, h2⟩
  · exact Or.inl (Or.inl h)
  rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
  · exact absurd rfl hab
  · exact Or.inr ⟨b, hb', hab.symm, h2, h1⟩
  · exact Or.inr ⟨a, ha', hab, h1, h2⟩
  · exact Or.inl (Or.inr ⟨a, ha', b, hb', hab, h1, h2⟩)

theorem Drawn.subset (h : Drawn S Γ n L) : ∀ c ∈ Γ, c ∈ L := by
  induction h with
  | start => exact fun _ ↦ id
  | draw _ _ _ _ _ ih => exact fun c hc ↦ List.mem_cons_of_mem _ (ih c hc)

/-- One can always draw more circles. -/
theorem Drawn.extend {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (h : Drawn S Γ n L) (k : ℕ) :
    ∃ L', Drawn S Γ (n + k) L' ∧ ∀ c ∈ L, c ∈ L' := by
  induction k with
  | zero => exact ⟨L, h, fun _ ↦ id⟩
  | succ k ih =>
    obtain ⟨L', h1, h2⟩ := ih
    exact ⟨_, .draw h1 (Or.inl ha) (Or.inl ha) (Or.inl hb) hab,
      fun c hc ↦ List.mem_cons_of_mem _ (h2 c hc)⟩

theorem Drawn.extend_to {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (h : Drawn S Γ n L)
    {m : ℕ} (hm : n ≤ m) : ∃ L', Drawn S Γ m L' ∧ points S L ⊆ points S L' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨L', h1, h2⟩ := h.extend ha hb hab k
  exact ⟨L', h1, points_mono h2⟩

/-! ### Similarities -/

/-- The image of a circle under `z ↦ u + v z`. -/
noncomputable def Circle.map (u v : ℂ) (c : Circle) : Circle := ⟨u + v * c.center, ‖v‖ * c.radius⟩

theorem dist_similar (u v z w : ℂ) : dist (u + v * z) (u + v * w) = ‖v‖ * dist z w := by
  rw [dist_eq, dist_eq, ← norm_mul]
  congr 1
  ring

theorem mem_points_map {u v : ℂ} (hv : v ≠ 0) (h : z ∈ points S L) :
    u + v * z ∈ points ((fun z ↦ u + v * z) '' S) (L.map (Circle.map u v)) := by
  rcases h with h | ⟨c, hc, d, hd, hne, h1, h2⟩
  · exact Or.inl ⟨z, h, rfl⟩
  · refine Or.inr ⟨_, List.mem_map_of_mem hc, _, List.mem_map_of_mem hd, fun h0 ↦ hne ?_, ?_, ?_⟩
    · exact mul_left_cancel₀ hv (add_left_cancel h0)
    · exact (dist_similar u v z c.center).trans (congrArg (‖v‖ * ·) h1)
    · exact (dist_similar u v z d.center).trans (congrArg (‖v‖ * ·) h2)

/-- A similarity carries a construction to another one with as many circles. -/
theorem Drawn.map {u v : ℂ} (hv : v ≠ 0) (h : Drawn S Γ n L) :
    Drawn ((fun z ↦ u + v * z) '' S) (Γ.map (Circle.map u v)) n (L.map (Circle.map u v)) := by
  induction h with
  | start => exact .start
  | draw _ hp hd he hde ih =>
    have h1 := Drawn.draw ih (mem_points_map (u := u) hv hp) (mem_points_map (u := u) hv hd)
      (mem_points_map (u := u) hv he) fun h0 ↦ hde (mul_left_cancel₀ hv (add_left_cancel h0))
    rwa [dist_similar] at h1

theorem ConstructibleIn.map {u v : ℂ} (hv : v ≠ 0) (h : ConstructibleIn S Γ n z) :
    ConstructibleIn ((fun z ↦ u + v * z) '' S) (Γ.map (Circle.map u v)) n (u + v * z) :=
  let ⟨_, h1, h2⟩ := h
  ⟨_, h1.map hv, mem_points_map hv h2⟩

end MohrMascheroni
