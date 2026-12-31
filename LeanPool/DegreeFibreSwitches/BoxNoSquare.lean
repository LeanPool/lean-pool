/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxCore

/-!
# Edges of a simple cycle

All statements concern the edges traversed by the displayed walk itself.
The ambient graph may contain additional chords.
-/

@[expose] public section
namespace DegreeBox

variable {n : Nat} {a b d e z : Fin n} {w : List (Fin n)}

private theorem orientations {s t : Fin n} (h : edge a b = edge s t) :
    (a = s ∧ b = t) ∨ (a = t ∧ b = s) := by
  unfold edge at h
  split at h <;> split at h <;> simp only [Prod.mk.injEq] at h <;> grind

private theorem flip_edge (s t : Fin n) : edge s t = edge t s := by
  unfold edge
  split <;> split <;> simp <;> omega

private theorem endpoints {s t : Fin n} (h : edge a b ∈ walk s w t) :
    a ∈ s :: t :: w ∧ b ∈ s :: t :: w := by
  induction w generalizing s with
  | nil =>
    rw [walk, List.mem_singleton] at h
    have := orientations h
    simp only [List.mem_cons]
    grind
  | cons x xs ih =>
    rw [walk, List.mem_cons] at h
    rcases h with h | h
    · have := orientations h
      simp only [List.mem_cons]
      grind
    · have := ih h
      simp only [List.mem_cons] at this ⊢
      grind

private theorem open_nodup {s t : Fin n}
    (nd : (s :: w).Nodup) (ht : t ∉ s :: w) : (walk s w t).Nodup := by
  induction w generalizing s with
  | nil => simp [walk]
  | cons x xs ih =>
    obtain ⟨hn, hnd⟩ := List.nodup_cons.mp nd
    rw [walk, List.nodup_cons]
    refine ⟨?_, ih hnd (fun h => ht (List.mem_cons_of_mem _ h))⟩
    intro h
    have hm := (endpoints h).1
    simp only [List.mem_cons] at hn ht hm
    grind

/-- No unordered edge is traversed twice on the given long simple cycle. -/
theorem walk_cycle_nodup (nd : (z :: w).Nodup) (long : 6 ≤ w.length + 1) :
    (walk z w z).Nodup := by
  match w with
  | [] => simp at long
  | [_] => simp at long
  | x :: y :: xs =>
    obtain ⟨hz, hnd⟩ := List.nodup_cons.mp nd
    rw [walk, List.nodup_cons]
    refine ⟨?_, open_nodup hnd hz⟩
    rw [walk, List.mem_cons]
    rintro (h | h)
    · have := orientations h
      simp only [List.mem_cons] at hz
      grind
    · have := (endpoints h).2
      have hx := (List.nodup_cons.mp hnd).1
      simp only [List.mem_cons] at hz hx this
      grind

-- At an endpoint occurring nowhere else, only the first edge is incident.
private theorem first_neighbor {x : Fin n}
    (nd : (a :: x :: w).Nodup) (az : a ≠ z)
    (h : edge a b ∈ walk a (x :: w) z) : x = b := by
  rw [walk, List.mem_cons] at h
  rcases h with h | h
  · have := orientations h
    grind
  · have := (endpoints h).1
    have hn := (List.nodup_cons.mp nd).1
    simp only [List.mem_cons] at hn this
    grind

-- The corresponding uniqueness at the final endpoint.
private theorem last_neighbor {s : Fin n}
    (fresh : z ∉ s :: w) (h : edge z a ∈ walk s w z)
    (k : edge z b ∈ walk s w z) : a = b := by
  induction w generalizing s with
  | nil =>
    rw [walk, List.mem_singleton] at h k
    have ha := orientations h
    have hb := orientations k
    grind
  | cons x xs ih =>
    rw [walk, List.mem_cons] at h k
    refine ih (fun ht => fresh (List.mem_cons_of_mem s ht)) ?_ ?_
    · apply h.resolve_left
      intro he
      have := orientations he
      simp only [List.mem_cons] at fresh
      grind
    · apply k.resolve_left
      intro he
      have := orientations he
      simp only [List.mem_cons] at fresh
      grind

-- Discard one leading edge if either of its endpoints is avoided.
private theorem past_step {s x t : Fin n} (h : edge a b ∈ walk s (x :: w) t)
    (avoid : (s ≠ a ∧ s ≠ b) ∨ (x ≠ a ∧ x ≠ b)) :
    edge a b ∈ walk x w t := by
  rw [walk, List.mem_cons] at h
  apply h.resolve_left
  intro he
  have := orientations he
  grind

-- Starting with a,b forces the next three vertices to be d,e,a.
-- The fourth vertex after the start is still an internal vertex.
private theorem early_return {x y t : Fin n}
    (nd : (a :: b :: x :: y :: t :: w).Nodup) (four : [a,b,d,e].Nodup)
    (bd : edge b d ∈ walk a (b :: x :: y :: t :: w) a)
    (de : edge d e ∈ walk a (b :: x :: y :: t :: w) a)
    (ea : edge e a ∈ walk a (b :: x :: y :: t :: w) a) : False := by
  obtain ⟨ha, n₁⟩ := List.nodup_cons.mp nd
  have n₂ := (List.nodup_cons.mp n₁).2
  have n₃ := (List.nodup_cons.mp n₂).2
  simp only [List.nodup_cons, List.mem_cons] at four
  have bd₁ := past_step bd (by grind)
  have hx : x = d := first_neighbor n₁ (by grind) bd₁
  subst x
  have de₁ := past_step de (by grind)
  have de₂ := past_step de₁ (by grind)
  have hy : y = e := first_neighbor n₂ (by grind) de₂
  subst y
  have ea₁ := past_step ea (by grind)
  have ea₂ := past_step ea₁ (by grind)
  have ea₃ := past_step ea₂ (by grind)
  have ht : t = a := first_neighbor n₃ (by grind) ea₃
  subst t
  simp at ha

private theorem at_start (nd : (a :: w).Nodup) (long : 6 ≤ w.length + 1)
    (four : [a,b,d,e].Nodup) (ab : edge a b ∈ walk a w a)
    (bd : edge b d ∈ walk a w a) (de : edge d e ∈ walk a w a)
    (ea : edge e a ∈ walk a w a) : False := by
  match w with
  | [] | [_] | [_,_] | [_,_,_] => simp at long
  | x :: y :: r :: s :: xs =>
    by_cases xb : x = b
    · subst x
      exact early_return nd four bd de ea
    by_cases xe : x = e
    · subst x
      have rev : [a,e,d,b].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at four ⊢
        grind
      rw [flip_edge b d] at bd
      rw [flip_edge d e] at de
      rw [flip_edge a b] at ab
      exact early_return nd rev de bd ab
    -- Otherwise the two distinct neighbors would both occur at the end.
    rw [flip_edge e a] at ea
    have ne : b ≠ e := by
      simp only [List.nodup_cons, List.mem_cons] at four
      grind
    have ha := (List.nodup_cons.mp nd).1
    have ax : a ≠ x := fun h => ha (List.mem_cons.mpr (.inl h))
    have hb := past_step ab (.inr ⟨Ne.symm ax, xb⟩)
    have he := past_step ea (.inr ⟨Ne.symm ax, xe⟩)
    exact ne (last_neighbor ha hb he)

private theorem walk_parts (s : Fin n) (u : List (Fin n)) (x : Fin n)
    (v : List (Fin n)) (t : Fin n) :
    walk s (u ++ x :: v) t = walk s u x ++ walk x v t := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, walk, ih]

/-- A long simple cycle cannot contain all four edges of a square.
    This does not require the ambient graph to be chordless. -/
theorem walk_no_square (nd : (z :: w).Nodup) (long : 6 ≤ w.length + 1)
    (four : [a,b,d,e].Nodup) (ab : edge a b ∈ walk z w z)
    (bd : edge b d ∈ walk z w z) (de : edge d e ∈ walk z w z)
    (ea : edge e a ∈ walk z w z) : False := by
  by_cases hz : a = z
  · subst z
    exact at_start nd long four ab bd de ea
  have ha : a ∈ w := by
    have hm := (endpoints ab).1
    simpa only [List.mem_cons, hz, false_or] using hm
  obtain ⟨u, v, rfl⟩ := List.append_of_mem ha
  -- Rotate the start to a. The two pieces swap order, not orientation.
  have pn : ((z :: u) ++ (a :: v)).Perm ((a :: v) ++ (z :: u)) :=
    List.perm_append_comm
  have hn : (a :: (v ++ z :: u)).Nodup := pn.nodup_iff.mp nd
  have hl : 6 ≤ (v ++ z :: u).length + 1 := by
    simp only [List.length_append, List.length_cons] at long ⊢
    omega
  have perm : (walk z (u ++ a :: v) z).Perm (walk a (v ++ z :: u) a) := by
    rw [walk_parts, walk_parts]
    exact List.perm_append_comm
  exact at_start hn hl four (perm.mem_iff.mp ab) (perm.mem_iff.mp bd)
    (perm.mem_iff.mp de) (perm.mem_iff.mp ea)

end DegreeBox
