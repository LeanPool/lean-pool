/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Main

/-! # A second definition of a simple polygon

The folder `Audit` compares the formal statement of Theorem 1.2, `VertexGuards.MainStatement`, with
other definitions, which do not use it. This file has the definition of a simple polygon,
`VertexGuards.PolygonCoordinates.Poly`, as in a
textbook. It uses neither `VertexGuards.Polygon` nor Mathlib's `segment` and `ZMod`: there are `n
≥ 3` different
points `v 0, .., v (n-1)`; edge `i` joins `v i` to the next point (after the last comes the
first); edges that
follow each other meet only in their common corner; other edges do not meet. Edges may have any
direction. A
corner of 180 degrees is allowed and counts as a corner.

`Poly.toPkg` and `ofPkg` prove that these polygons and those of `VertexGuards.Polygon` are the
same. -/

@[expose] public section

namespace VertexGuards.PolygonCoordinates

/-- the points between `a` and `b`, ends included: `(1 - t) a + t b` with `0 ≤ t ≤ 1` -/
def between (a b : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)}

/-- the number after `i`, going round -/
def nxt {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- a simple closed polygon with `n` corners -/
structure Poly (n : ℕ) where
  /-- the corners in order -/
  v : Fin n → ℝ × ℝ
  three : 3 ≤ n
  different : ∀ i j, v i = v j → i = j
  consecutive : ∀ i x, x ∈ between (v i) (v (nxt i)) → x ∈ between (v (nxt i)) (v (nxt (nxt i))) →
    x = v (nxt i)
  others : ∀ i j, i ≠ j → nxt i ≠ j → nxt j ≠ i →
    ∀ x, x ∈ between (v i) (v (nxt i)) → x ∉ between (v j) (v (nxt j))

/-- the point `x` lies on an edge of the polygon -/
def Poly.On {n : ℕ} (p : Poly n) (x : ℝ × ℝ) : Prop := ∃ i, x ∈ between (p.v i) (p.v (nxt i))

/-! ## The polygons of `VertexGuards.Polygon` are the same ones, with the same number of corners -/
open Set

theorem between_eq (a b : ℝ × ℝ) : between a b = segment ℝ a b := by
  rw [segment_eq_image]
  ext x
  constructor
  · rintro ⟨t, h0, h1, rfl⟩; exact ⟨t, ⟨h0, h1⟩, by ext <;> simp⟩
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨t, h0, h1, by ext <;> simp⟩

theorem nxt_eq {m : ℕ} (i : Fin (m + 1)) : nxt i = i + 1 := by
  ext; simp [nxt, Fin.val_add]

/-- every `Poly` is a `VertexGuards.Polygon`: with the same number of corners, the same corners,
and the same
curve -/
theorem Poly.toPkg {n : ℕ} (p : Poly n) : ∃ C : VertexGuards.Polygon, C.N = n ∧ (∀ j, ∃ i,
  C.corner j = p.v i) ∧
    (∀ i, ∃ j, C.corner j = p.v i) ∧ C.carrier = {x | p.On x} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := p.three; omega⟩
  have h1 : ∀ i : Fin (m + 1), p.v i ≠ p.v (i + 1) := by
    intro i h
    have h2 := congrArg Fin.val (p.different _ _ h)
    have h3 := p.three
    rw [Fin.val_add_one] at h2
    split_ifs at h2 with h4
    · rw [h4] at h2; simp at h2; omega
    · omega
  have h2 : ∀ i : Fin (m + 1), segment ℝ (p.v i) (p.v (i + 1)) ∩ segment ℝ (p.v (i + 1)) (p.v (i +
    1 + 1)) =
      {p.v (i + 1)} := by
    intro i
    ext x
    refine ⟨fun h => ?_, ?_⟩
    · have := p.consecutive i x
      simp only [nxt_eq, between_eq] at this
      exact this h.1 h.2
    · rintro rfl; exact ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩
  have h3 : ∀ i j : Fin (m + 1), i ≠ j → i + 1 ≠ j → j + 1 ≠ i →
      Disjoint (segment ℝ (p.v i) (p.v (i + 1))) (segment ℝ (p.v j) (p.v (j + 1))) := by
    intro i j a b c
    rw [Set.disjoint_left]
    have := p.others i j a (by rwa [nxt_eq]) (by rwa [nxt_eq])
    simp only [nxt_eq, between_eq] at this
    exact fun x => this x
  refine ⟨{ N := m + 1, corner := p.v, ne_next := h1, consecutive := h2, simple := h3 }, rfl,
    fun j => ⟨j, rfl⟩, fun i => ⟨i, rfl⟩, ?_⟩
  ext x
  have : x ∈ {x | p.On x} ↔ ∃ i : Fin (m + 1), x ∈ segment ℝ (p.v i) (p.v (i + 1)) := by
    simp only [Poly.On, mem_ofPred_eq, nxt_eq, between_eq]
  exact mem_iUnion.trans this.symm

/-- every `VertexGuards.Polygon` is a `Poly`, with the same number of corners, the same corners,
and the same
curve. So `VertexGuards.Polygon` admits no "polygon" with one or two corners or with a corner that
is used
twice. -/
theorem ofPkg (C : VertexGuards.Polygon) : ∃ p : Poly C.N, (∀ j, ∃ i, C.corner j = p.v i) ∧
    (∀ i, ∃ j, C.corner j = p.v i) ∧ C.carrier = {x | p.On x} := by
  obtain ⟨N, v, ne, cons, simple⟩ := C
  rename_i pos
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by have := pos.out; omega⟩
  change ∃ p : Poly (m + 1), _
  let w : Fin (m + 1) → ℝ × ℝ := v
  have ne' : ∀ i : Fin (m + 1), w i ≠ w (i + 1) := ne
  have cons' : ∀ i : Fin (m + 1), segment ℝ (w i) (w (i + 1)) ∩ segment ℝ (w (i + 1)) (w (i + 1 +
    1)) =
      {w (i + 1)} := cons
  have simple' : ∀ i j : Fin (m + 1), i ≠ j → i + 1 ≠ j → j + 1 ≠ i →
    Disjoint (segment ℝ (w i) (w (i + 1))) (segment ℝ (w j) (w (j + 1))) := simple
  have three : 3 ≤ m + 1 := by
    by_contra h
    have h2 : m = 0 ∨ m = 1 := by omega
    rcases h2 with rfl | rfl
    · exact ne' 0 rfl
    · have h3 := cons' 0
      have h4 : (0 : Fin 2) + 1 + 1 = 0 := rfl
      rw [h4] at h3
      have : w 0 ∈ ({w (0 + 1)} : Set (ℝ × ℝ)) := h3 ▸ ⟨left_mem_segment _ _ _, right_mem_segment
        _ _ _⟩
      exact ne' 0 this
  have diff : ∀ i j : Fin (m + 1), w i = w j → i = j := by
    intro i j h
    by_contra h1
    by_cases h2 : i + 1 = j
    · subst h2; exact ne' _ h
    by_cases h3 : j + 1 = i
    · subst h3; exact ne' _ h.symm
    · exact Set.disjoint_left.1 (simple' i j h1 h2 h3) (left_mem_segment _ _ _) (h ▸
        left_mem_segment _ _ _)
  refine ⟨⟨w, three, diff, ?_, ?_⟩, fun j => ⟨j, rfl⟩, fun i => ⟨i, rfl⟩, ?_⟩
  · intro i x
    simp only [nxt_eq, between_eq]
    exact fun h1 h2 => mem_singleton_iff.1 (cons' i ▸ ⟨h1, h2⟩)
  · intro i j
    simp only [nxt_eq, between_eq]
    exact fun h1 h2 h3 x h4 => Set.disjoint_left.1 (simple' i j h1 h2 h3) h4
  · ext x
    simp only [Poly.On, mem_ofPred_eq, nxt_eq, between_eq]
    exact mem_iUnion

end VertexGuards.PolygonCoordinates
