/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxCore

/-!
# Degrees along alternating walks

Each internal visit contributes once to each colour, including repeated visits.
The first edge is even-indexed. The parity of the last edge determines which
colour receives the final incidence.
-/

@[expose] public section
namespace DegreeBox

variable {n : Nat}

private theorem first_deg (a b : Fin n) (G : Graph n) (v : Fin n)
    (hlt : (edge a b).1.val < (edge a b).2.val) :
    deg (edge a b :: G) v =
      deg G v + (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
  have ne : a ≠ b := by
    intro h
    subst b
    simp [edge] at hlt
  have hit : ((edge a b).1 = v ∨ (edge a b).2 = v) ↔ (a = v ∨ b = v) := by
    unfold edge
    split <;> simp [or_comm]
  simp only [deg, List.filter_cons, decide_eq_true_eq, hit]
  by_cases ha : a = v
  · have hb : b ≠ v := fun h => ne (ha.trans h.symm)
    simp [ha, hb]
  · by_cases hb : b = v <;> simp [ha, hb]

private theorem first_even (e : Edge n) (G : Graph n) :
    evens (e :: G) = e :: odds G := by
  cases G <;> rfl

private theorem first_odd (e : Edge n) (G : Graph n) :
    odds (e :: G) = evens G := rfl

/-- Split the degree count into internal visits and the two end incidences. -/
private theorem walk_counts {a b : Fin n} {u : List (Fin n)}
    (hc : Clean (walk a u b)) (v : Fin n) :
    deg (evens (walk a u b)) v =
      u.count v + (if a = v then 1 else 0) + (if u.length % 2 = 0 ∧ b = v then 1 else 0) ∧
    deg (odds (walk a u b)) v =
      u.count v + (if u.length % 2 = 1 ∧ b = v then 1 else 0) := by
  induction u generalizing a with
  | nil =>
    have hlt := hc (edge a b) (by simp [walk])
    change deg (edge a b :: []) v = _ ∧ deg [] v = _
    rw [first_deg a b [] v hlt]
    simp [deg]
  | cons x xs ih =>
    rw [walk] at hc
    have hlt := hc (edge a x) (List.mem_cons_self ..)
    have ht : Clean (walk x xs b) := fun e he => hc e (List.mem_cons_of_mem _ he)
    obtain ⟨le, lo⟩ := ih ht
    rw [walk, first_even, first_odd, first_deg a x _ v hlt, lo, le]
    simp only [List.count_cons, beq_iff_eq, List.length_cons]
    by_cases h : xs.length % 2 = 0
    · have h' : (xs.length + 1) % 2 = 1 := by omega
      simp [h, h', Nat.add_comm, Nat.add_left_comm]
    · have h₁ : xs.length % 2 = 1 := by omega
      have h' : (xs.length + 1) % 2 = 0 := by omega
      simp [h₁, h', Nat.add_comm, Nat.add_left_comm]

/-- Even closed walks match the vertex count separately in each colour. -/
theorem closed_even {a : Fin n} {w : List (Fin n)} (hc : Clean (walk a w a))
    (h : w.length % 2 = 1) (v : Fin n) :
    deg (evens (walk a w a)) v = (a :: w).count v ∧
    deg (odds (walk a w a)) v = (a :: w).count v := by
  obtain ⟨le, lo⟩ := walk_counts hc v
  simp [le, lo, h, List.count_cons]

/-- On an odd walk the even-indexed colour receives both end incidences. -/
theorem odd_ends {a b : Fin n} {u : List (Fin n)} (hc : Clean (walk a u b))
    (h : u.length % 2 = 0) (v : Fin n) :
    deg (evens (walk a u b)) v =
      deg (odds (walk a u b)) v + (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
  obtain ⟨le, lo⟩ := walk_counts hc v
  simp [le, lo, h]

/-- The alternating classes of an even closed walk have the same degrees. -/
theorem closed_same {a : Fin n} {w : List (Fin n)} (hc : Clean (walk a w a))
    (h : w.length % 2 = 1) : Same (evens (walk a w a)) (odds (walk a w a)) := by
  intro v
  obtain ⟨le, lo⟩ := closed_even hc h v
  exact le.trans lo.symm

/-- Each copy of a pair contributes to the degree of its first endpoint. -/
theorem count_le_deg (G : Graph n) (e : Edge n) : G.count e ≤ deg G e.1 := by
  unfold deg
  induction G with
  | nil => simp
  | cons a G ih =>
    by_cases h : a = e
    · subst a
      simpa [List.count_cons] using ih
    · simp only [List.count_cons, beq_iff_eq, ite_eq_right h, Nat.add_zero, List.filter_cons]
      split
      · exact Nat.le.step ih
      · exact ih

/-- Both endpoints of a traversed edge occur among the displayed vertices. -/
theorem walk_mem {a b : Fin n} {u : List (Fin n)} {e : Edge n}
    (he : e ∈ walk a u b) : e.1 ∈ a :: b :: u ∧ e.2 ∈ a :: b :: u := by
  induction u generalizing a with
  | nil =>
    rw [walk, List.mem_singleton] at he
    subst e
    unfold edge
    split <;> simp
  | cons x xs ih =>
    rw [walk, List.mem_cons] at he
    rcases he with rfl | he
    · unfold edge
      split <;> simp
    · obtain ⟨l, r⟩ := ih he
      simp only [List.mem_cons] at l r ⊢
      grind

end DegreeBox
