/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.IndependentDominationExtremal.GridEnum
public import LeanPool.IndependentDominationExtremal.GridTags

/-!
# Degrees in the equality family

A grid vertex sees five labels in each side. A side vertex sees a
five-by-eight rectangle in the grid and the rest of its own clique.
We first count its closed neighborhood to keep the singleton separate.
-/

namespace MaxInd.Grid

variable {t : Nat}

private theorem allTagCount : sz tags (fun _ => True) = 8 := by
  exact (sz_univ tags).trans (by decide : tags.length = 8)

/-- The two visible subsets of the side cliques each have size 100t. -/
public theorem grid_degree (i j : K) (k : Fin t) :
    sz (vertices t) (adj (.grid i j k)) = 200 * t := by
  have hdis : ∀ x : Vertex t,
      part false (fun a => ¬ hidden i a) x →
      ¬ part true (fun a => ¬ hidden j a) x := by
    intro x
    cases x with
    | grid u v l => simp [part]
    | side b a l => cases b <;> simp [part]
  have he : sz (vertices t) (adj (.grid i j k)) =
      sz (vertices t) (fun x =>
        part false (fun a => ¬ hidden i a) x ∨
        part true (fun a => ¬ hidden j a) x) := by
    apply sz_congr
    intro x
    cases x with
    | grid u v l => simp [adj, part]
    | side b a l => cases b <;> simp [adj, part, coord]
  rw [he, sz_or _ _ _ hdis, side_size, side_size, seen_card, seen_card]
  omega

private def visibleGrid (b : Bool) (a : K) : Vertex t → Prop
  | .grid i j _ => ¬ hidden (coord b i j) a
  | .side .. => False

private theorem visibleGridCount (t : Nat) (b : Bool) (a : K) :
    sz (vertices t) (visibleGrid b a) = 40 * t := by
  cases b with
  | false =>
    have he : sz (vertices t) (visibleGrid false a) =
        sz (vertices t) (rect (fun i => ¬ hidden i a) (fun _ => True)) := by
      apply sz_congr
      intro x
      cases x <;> simp [visibleGrid, rect, coord]
    rw [he, rect_size, seen_card_rev, allTagCount] <;> omega
  | true =>
    have he : sz (vertices t) (visibleGrid true a) =
        sz (vertices t) (rect (fun _ => True) (fun j => ¬ hidden j a)) := by
      apply sz_congr
      intro x
      cases x <;> simp [visibleGrid, rect, coord]
    rw [he, rect_size, seen_card_rev, allTagCount] <;> omega

private theorem sideClosedCount (b : Bool) (a : K) (k : Fin (20 * t)) :
    sz (vertices t) (fun x => adj (.side b a k) x ∨ x = .side b a k) =
      200 * t := by
  have hdis : ∀ x : Vertex t,
      part b (fun _ => True) x → ¬ visibleGrid b a x := by
    intro x
    cases x <;> simp [part, visibleGrid]
  have he : sz (vertices t) (fun x => adj (.side b a k) x ∨ x = .side b a k) =
      sz (vertices t) (fun x => part b (fun _ => True) x ∨ visibleGrid b a x) := by
    apply sz_congr
    intro x
    cases x with
    | grid i j l => simp [adj, part, visibleGrid]
    | side c d l =>
      by_cases hbc : b = c
      · subst c
        by_cases h : a = d ∧ k = l
        · obtain ⟨rfl, rfl⟩ := h
          simp [adj, part, visibleGrid]
        · have hne : adj (.side b a k : Vertex t) (.side b d l) := ⟨rfl, h⟩
          simp [hne, part, visibleGrid]
      · have hcb : c ≠ b := fun h => hbc h.symm
        simp [adj, part, visibleGrid, hbc, hcb]
  rw [he, sz_or _ _ _ hdis, side_size, allTagCount, visibleGridCount]
  omega

/-- A side vertex has 40t grid neighbors and 160t − 1 side neighbors. -/
public theorem side_degree (b : Bool) (a : K) (k : Fin (20 * t)) :
    sz (vertices t) (adj (.side b a k)) = 200 * t - 1 := by
  have hdis : ∀ x : Vertex t, adj (.side b a k) x → ¬ x = .side b a k := by
    intro x hx he
    subst x
    exact hx.2 ⟨rfl, rfl⟩
  have hc := sideClosedCount (t := t) b a k
  rw [sz_or _ _ _ hdis,
    sz_singleton (vertices t) (enum_nodup t) (enum_cover t) (.side b a k)] at hc
  omega

/-- For positive multiplicity the grid is precisely the maximum-degree set. -/
public theorem top_iff (ht : 1 ≤ t) (x : Vertex t) : top x ↔ isGrid x := by
  cases x with
  | grid i j k =>
    constructor
    · intro _
      exact True.intro
    · intro _ y
      rw [grid_degree i j k]
      cases y with
      | grid u v l => rw [grid_degree u v l] <;> exact Nat.le_refl _
      | side b a l =>
        rw [side_degree]
        exact Nat.sub_le _ _
  | side b a k =>
    constructor
    · intro h
      have hle := h (.grid 0 0 ⟨0, ht⟩)
      rw [grid_degree, side_degree] at hle
      change False
      omega
    · intro h
      exact False.elim h

end MaxInd.Grid
