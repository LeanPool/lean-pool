/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.WordCycle

/-!
# Deleting constant edges from a closed walk

Words are written in group multiplication order, so the first entry
is the last edge traversed. Only the two endpoints of a deleted step
have to agree. No assumption on runs of consecutive deletions is used.
-/
@[expose] public section

namespace WhiteheadDirect
variable {R S V J : Type}

/-- The oriented edge list forms a path from the first vertex to the last. -/
def Runs (a b : R → V) : List R → V → V → Prop
  | [], x, y => x = y
  | p :: w, x, y => b p = y ∧ Runs a b w x (a p)

namespace Runs
variable {a b : R → V}

theorem cut {l r : List R} {x y : V} (h : Runs a b (l ++ r) x y) :
    ∃ z, Runs a b l z y ∧ Runs a b r x z := by
  induction l generalizing y with
  | nil => exact ⟨y,rfl,h⟩
  | cons p l ih =>
    obtain ⟨z,hz,hr⟩ := ih h.2
    exact ⟨z,⟨h.1,hz⟩,hr⟩

theorem filtered (keep : R → Bool) (l : List R) (x y : V) (h : Runs a b l x y)
    (erased : ∀ p ∈ l, keep p = false → b p = a p) :
    Runs a b (l.filter keep) x y := by
  induction l generalizing y with
  | nil => exact h
  | cons p l ih =>
    have step := ih _ h.2 (fun q hq => erased q (List.mem_cons_of_mem _ hq))
    cases eq : keep p with
    | true => rw [List.filter_cons_of_pos eq]; exact ⟨h.1,step⟩
    | false =>
      rw [List.filter_cons_of_neg (by simp [eq]),← show a p = y from
        (erased _ List.mem_cons_self eq).symm.trans h.1]
      exact step

theorem rename {c d : S → V} (f : S → R) (l : List S) (x y : V)
    (h : Runs a b (l.map f) x y)
    (eq : ∀ p ∈ l, c p = a (f p) ∧ d p = b (f p)) : Runs c d l x y := by
  induction l generalizing y with
  | nil => exact h
  | cons p l ih =>
    obtain ⟨s,t⟩ := eq p List.mem_cons_self
    refine ⟨t.trans h.1,?_⟩
    rw [s]
    exact ih _ h.2 (fun q hq => eq q (List.mem_cons_of_mem _ hq))

theorem close {w : J → List R} {owner : R → J} (C : WordCycle w owner)
    (j : J) (join : ∀ p ∈ w j, b p = a (C.next p)) :
    ∃ x, Runs a b (w j) x x := by
  obtain ⟨p,hp⟩ := C.nonempty j
  obtain ⟨u,v,eq⟩ := List.append_of_mem ((C.mem j _).mpr hp)
  have ne : w j ≠ [] := by simp [eq]
  obtain ⟨q,l,head⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨r,last⟩ := ((C.adjacent j q [] l head).resolve_left (by simp)).2
  have aux (t : List R) (z : R) (rest : List R)
      (start : w j = t ++ z :: rest) (fin : ∃ d, z :: rest = d ++ [C.next q]) :
      Runs a b (z :: rest) (a (C.next q)) (b z) := by
    induction rest generalizing t z with
    | nil =>
      obtain ⟨d,h⟩ := fin
      cases d with
      | nil => exact ⟨rfl,congrArg a (List.cons.inj h).1.symm⟩
      | cons => simp at h
    | cons h r ih =>
      have step := C.order j h (t ++ [z]) r (by rw [start,List.append_assoc]; rfl)
      rw [← List.append_assoc,List.getLast?_concat] at step
      have hz : b h = a z := (join h (by simp [start])).trans (congrArg a step)
      refine ⟨rfl,?_⟩
      rw [← hz]
      apply ih (t ++ [z]) h (by rw [start,List.append_assoc]; rfl)
      obtain ⟨d,hd⟩ := fin
      cases d with
      | nil => simp at hd
      | cons x d => exact ⟨d,(List.cons.inj hd).2⟩
  refine ⟨a (C.next q),?_⟩
  have h := aux [] q l head ⟨r,last⟩
  rw [join q (by simp [head])] at h
  rwa [head]

theorem joined {w : J → List R} {owner : R → J} (C : WordCycle w owner)
    (p : R) {x : V} (h : Runs a b (w (owner p)) x x) : b p = a (C.next p) := by
  rcases C.step _ p rfl with ⟨l,r,eq⟩|⟨l,eq⟩|⟨eq,hn⟩
  · rw [eq] at h
    obtain ⟨z,_,hz⟩ := cut h
    exact hz.2.1
  · rw [eq] at h
    obtain ⟨z,_,hz⟩ := cut h.2
    exact h.1.trans (show x = a (C.next p) from hz.2)
  · rw [eq] at h
    rw [hn]
    exact h.1.trans h.2

end Runs
end WhiteheadDirect
