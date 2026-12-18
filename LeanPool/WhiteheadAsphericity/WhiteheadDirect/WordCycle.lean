/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.AlgebraImports

/-!
# Cyclic walks from lists of positions

Each list enumerates the distinct positions of one face, in the order of
factors in a fundamental group product. Traversing the boundary reads it
from right to left. At the left end the walk returns to the last position,
including the case of a one-letter word.
-/
@[expose] public section

namespace WhiteheadDirect

/-- A successor permutation on occurrences compatible with the cyclic relator lists. -/
structure WordCycle {J R : Type*} (w : J → List R) (owner : R → J) where
  /-- The successor occurrence in its relator. -/
  next : R → R
  mem : ∀ j p, p ∈ w j ↔ owner p = j
  nonempty : ∀ j, ∃ p, owner p = j
  same : ∀ p, owner (next p) = owner p
  cyclic : ∀ p q, owner p = owner q → ∃ n : ℕ, next^[n] p = q
  order : ∀ j p (u v : List R), w j = u ++ p :: v → next p = (v ++ u).getLast?.getD p

namespace WordCycle

variable {J R : Type*} {w : J → List R} {owner : R → J} (C : WordCycle w owner)

theorem bijective : Function.Bijective C.next := by
  constructor
  · intro p q eq
    obtain ⟨i,hi⟩ := C.cyclic (C.next p) p (C.same p)
    obtain ⟨k,hk⟩ := C.cyclic (C.next q) q (C.same q)
    rw [eq] at hi
    have period : C.next^[i+1] (C.next q) = C.next q := by
      rw [Nat.add_comm,Function.iterate_add_apply,hi]
      exact eq
    calc
      p = C.next^[i+1] q := by rw [Function.iterate_add_apply,Function.iterate_one,hi]
      _ = C.next^[i+1] (C.next^[k] (C.next q)) := by rw [hk]
      _ = q := by rw [←
        Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,period,hk]
  · intro p
    obtain ⟨i,hi⟩ := C.cyclic (C.next p) p (C.same p)
    exact ⟨C.next^[i] p, (Function.iterate_succ_apply' C.next i p).symm.trans hi⟩

theorem adjacent_of_order {p q : R} {u v : List R}
    (h : q = (v ++ u).getLast?.getD p) :
    (∃ x, u = x ++ [q]) ∨ (u = [] ∧ ∃ x, p :: v = x ++ [q]) := by
  by_cases hu : u = []
  · subst u
    refine .inr ⟨rfl,?_⟩
    by_cases hv : v = []
    · subst v
      exact ⟨[],congrArg (fun t => [t]) h.symm⟩
    obtain ⟨x,a,rfl⟩ := (show ∃ x a, v = x ++ [a] from
      ⟨_,_,(List.dropLast_append_getLast hv).symm⟩)
    rw [List.append_nil,List.getLast?_concat] at h
    exact ⟨p :: x,by rw [h]; rfl⟩
  · obtain ⟨x,a,rfl⟩ := (show ∃ x a, u = x ++ [a] from
      ⟨_,_,(List.dropLast_append_getLast hu).symm⟩)
    rw [← List.append_assoc,List.getLast?_concat] at h
    exact .inl ⟨x,by rw [h]; rfl⟩

theorem adjacent (j : J) (p : R) (u v : List R) (word : w j = u ++ p :: v) :
    (∃ x, u = x ++ [C.next p]) ∨ (u = [] ∧ ∃ x, p :: v = x ++ [C.next p]) :=
  adjacent_of_order (C.order j p u v word)

theorem step (j : J) (p : R) (own : owner p = j) :
    (∃ x y, w j = x ++ C.next p :: p :: y) ∨ (∃ x, w j = p :: x ++ [C.next p]) ∨
    (w j = [p] ∧ C.next p = p) := by
  obtain ⟨u,v,word⟩ := List.append_of_mem ((C.mem j p).mpr own)
  rcases C.adjacent j p u v word with ⟨x,hx⟩|⟨rfl,x,hx⟩
  · exact .inl ⟨x,v,by rw [word,hx,List.append_assoc]; rfl⟩
  · cases x with
    | nil =>
      obtain ⟨hp,rfl⟩ := List.cons.inj hx
      exact .inr (.inr ⟨word,hp.symm⟩)
    | cons a t =>
      obtain ⟨rfl,_⟩ := List.cons.inj hx
      exact .inr (.inl ⟨t,word.trans hx⟩)

/-- Each position has a unique decomposition into its prefix and suffix. -/
theorem unique_split (p : R) (u v x y : List R) (hd : (u ++ p :: v).Nodup)
    (he : u ++ p :: v = x ++ p :: y) : u = x ∧ v = y := by
  classical
  have pos (s t : List R) (h : (s ++ p :: t).Nodup) :
      (s ++ p :: t).idxOf p = s.length := by
    have absent : p ∉ s := fun hp =>
      (List.nodup_append.mp h).2.2 p hp p List.mem_cons_self rfl
    simp [List.idxOf_append_of_notMem absent]
  have len := pos u v hd
  rw [he,pos x y (he ▸ hd)] at len
  obtain ⟨eq,h⟩ := List.append_inj he len.symm
  exact ⟨eq,(List.cons.inj h).2⟩

/-- Travel from the right position to the left one without crossing
the basepoint. The number of steps is one plus the intervening length. -/
private theorem chain (l : List R) (f : R → R)
    (order : ∀ p u v, l = u ++ p :: v → f p = (v ++ u).getLast?.getD p)
    (p q : R) (u b v : List R) (word : l = u ++ p :: b ++ q :: v) :
    f^[b.length+1] q = p := by
  have pair (x y : R) (s t : List R) (h : l = s ++ x :: y :: t) : f y = x := by
    have he := order y (s ++ [x]) t (by rw [List.append_assoc]; exact h)
    rwa [← List.append_assoc,List.getLast?_concat] at he
  induction b generalizing p u with
  | nil => exact pair p q u v (by simpa using word)
  | cons a b ih =>
    have sub : l = (u ++ [p]) ++ a :: b ++ q :: v := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using word
    rw [List.length_cons,Function.iterate_succ_apply',ih a (u ++ [p]) sub]
    exact pair p a u (b ++ q :: v) (by simpa only [List.append_assoc,List.cons_append] using word)

theorem orbit (l : List R) (f : R → R)
    (order : ∀ p u v, l = u ++ p :: v → f p = (v ++ u).getLast?.getD p)
    (p q : R) (hp : p ∈ l) (hq : q ∈ l) : ∃ n : ℕ, f^[n] p = q := by
  cases l with
  | nil => simp at hp
  | cons a l =>
    obtain ⟨i,hi⟩ : ∃ i : ℕ, f^[i] p = a := by
      rcases List.mem_cons.mp hp with he|ht
      · exact ⟨0,he⟩
      obtain ⟨u,v,hu⟩ := List.append_of_mem ht
      exact ⟨_,chain _ f order a p [] u v (by rw [hu]; rfl)⟩
    obtain ⟨x,hx⟩ : ∃ x, a :: l = x ++ [f a] := by
      rcases adjacent_of_order (order a [] l rfl) with ⟨x,h⟩|⟨_,x,h⟩
      · simp at h
      · exact ⟨x,h⟩
    obtain ⟨k,hk⟩ : ∃ k : ℕ, f^[k] (f a) = q := by
      rw [hx] at hq
      rcases List.mem_append.mp hq with hq|he
      · obtain ⟨u,v,hu⟩ := List.append_of_mem hq
        exact ⟨_,chain _ f order q (f a) u v [] (by rw [hx,hu])⟩
      · exact ⟨0,(List.mem_singleton.mp he).symm⟩
    exact ⟨k + (i+1),by rw [Function.iterate_add_apply,Function.iterate_succ_apply',hi,hk]⟩

/-- Build the cyclic permutation solely from lists enumerating each
fibre without repetition. No decidable equality on positions is needed. -/
noncomputable def build (w : J → List R) (owner : R → J)
    (hw : ∀ j p, p ∈ w j ↔ owner p = j) (hn : ∀ j, (w j).Nodup)
    (hne : ∀ j, w j ≠ []) : WordCycle w owner := by
  have split (p : R) : ∃ t : List R × List R, w (owner p) = t.1 ++ p :: t.2 := by
    obtain ⟨u,v,h⟩ := List.append_of_mem ((hw (owner p) p).mpr rfl)
    exact ⟨(u,v),h⟩
  let cut (p : R) := Classical.choose (split p)
  have hc (p : R) : w (owner p) = (cut p).1 ++ p :: (cut p).2 :=
    Classical.choose_spec (split p)
  let f (p : R) := ((cut p).2 ++ (cut p).1).getLast?.getD p
  have order (j : J) (p : R) (u v : List R) (h : w j = u ++ p :: v) :
      f p = (v ++ u).getLast?.getD p := by
    have ho := (hw j p).mp (by simp [h])
    subst j
    obtain ⟨e₁,e₂⟩ := unique_split p _ _ u v ((hc p) ▸ hn (owner p)) ((hc p).symm.trans h)
    unfold f
    rw [e₁,e₂]
  refine ⟨f,hw,?_,?_,?_,order⟩
  · intro j
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (hne j)
    exact ⟨p,(hw j p).mp hp⟩
  · intro p
    apply (hw (owner p) (f p)).mp
    obtain ⟨u,v,h⟩ := List.append_of_mem ((hw (owner p) p).mpr rfl)
    rcases adjacent_of_order (order _ p u v h) with ⟨x,hx⟩|⟨rfl,x,hx⟩
    · rw [h,hx]
      exact List.mem_append.mpr (.inl (by simp))
    · rw [h,List.nil_append,hx]
      simp
  · intro p q eq
    exact orbit _ f (order (owner p)) p q ((hw _ _).mpr rfl) ((hw _ _).mpr eq.symm)

end WordCycle
end WhiteheadDirect
