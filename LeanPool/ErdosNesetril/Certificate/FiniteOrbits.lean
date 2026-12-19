/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import Mathlib.Data.List.Sort
public import Std.Data.HashSet

/-! Correctness of the increasing-order orbit traversal used to choose
representatives of graph masks. -/

@[expose] public section

namespace EN.Certificate

variable {α : Type*} [LinearOrder α] [BEq α] [LawfulBEq α] [Hashable α]

/-- The finite set of visited objects and the accumulated orbit representatives. -/
structure OrbitState (α : Type*) [BEq α] [Hashable α] where
  /-- The orbit representatives collected so far. -/
  reps : List α
  /-- The objects whose orbits have already been recorded. -/
  covered : Std.HashSet α

/-- The visited set is covered by the orbits of the representatives collected so far. -/
def OrbitState.Valid (orbit : α → List α) (s : OrbitState α) : Prop :=
  ∀ x, x ∈ s.covered ↔ ∃ r ∈ s.reps, x ∈ orbit r

/-- When the input was unseen, record it and mark every member of its orbit. -/
def stepOrbit (orbit : α → List α) (s : OrbitState α) (x : α) : OrbitState α :=
  if s.covered.contains x then s else
    ⟨x :: s.reps, (orbit x).foldl Std.HashSet.insert s.covered⟩

private theorem mem_fold_insert (s : Std.HashSet α) (xs : List α) (x : α) :
    x ∈ xs.foldl Std.HashSet.insert s ↔ x ∈ s ∨ x ∈ xs := by
  induction xs generalizing s with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.mem_insert, List.mem_cons, beq_iff_eq]
    rw [eq_comm (a := y) (b := x)]
    tauto

private theorem valid_step (orbit : α → List α) (s : OrbitState α) (x : α)
    (hs : s.Valid orbit) : (stepOrbit orbit s x).Valid orbit := by
  unfold stepOrbit
  split
  · exact hs
  · intro y
    change y ∈ (orbit x).foldl Std.HashSet.insert s.covered ↔ ∃ r ∈ x :: s.reps, y ∈ orbit r
    rw [mem_fold_insert, hs]
    simp [List.mem_cons, or_and_right, exists_or, or_comm]

private theorem step_covers (orbit : α → List α) (s : OrbitState α) (x y : α)
    (h : y ∈ s.covered ∨ y ∈ orbit x) (hs : s.Valid orbit)
    (htrans : ∀ a b c, b ∈ orbit a → c ∈ orbit b → c ∈ orbit a) :
    y ∈ (stepOrbit orbit s x).covered := by
  unfold stepOrbit
  split
  · rename_i hx
    rcases h with h | h
    · exact h
    · have hxmem : x ∈ s.covered := by simpa using hx
      obtain ⟨r, hr, hx'⟩ := (hs x).mp hxmem
      exact (hs y).mpr ⟨r, hr, htrans r x y hx' h⟩
  · exact (mem_fold_insert s.covered (orbit x) y).mpr h

private theorem fold_valid_min (orbit : α → List α)
    (hrefl : ∀ a, a ∈ orbit a)
    (hsymm : ∀ a b, b ∈ orbit a → a ∈ orbit b)
    (htrans : ∀ a b c, b ∈ orbit a → c ∈ orbit b → c ∈ orbit a)
    (xs : List α) (state : OrbitState α) (hs : state.Valid orbit)
    (horder : xs.Pairwise (· ≤ ·))
    (hskipped : ∀ y, y ∉ xs → y ∈ state.covered)
    (hmin : ∀ r ∈ state.reps, ∀ y ∈ orbit r, r ≤ y) :
    let result := xs.foldl (stepOrbit orbit) state
    (∀ x, ∃ r ∈ result.reps, x ∈ orbit r) ∧ (∀ r ∈ result.reps, ∀ y ∈ orbit r, r ≤ y) := by
  induction xs generalizing state with
  | nil =>
    exact ⟨fun x => (hs x).mp (hskipped x (by simp)), hmin⟩
  | cons x xs ih =>
    have hp := List.pairwise_cons.mp horder
    have hmin' : ∀ r ∈ (stepOrbit orbit state x).reps, ∀ y ∈ orbit r, r ≤ y := by
      unfold stepOrbit
      split
      · exact hmin
      · rename_i hx
        intro r hr y hy
        rcases List.mem_cons.mp hr with heq | hr
        · subst r
          by_contra hxy
          have hylt := lt_of_not_ge hxy
          have hyn : y ∉ x :: xs := by
            intro hy'
            rcases List.mem_cons.mp hy' with rfl | hy'
            · exact (lt_irrefl _ hylt)
            · exact hylt.not_ge (hp.1 y hy')
          have hcov := hskipped y hyn
          obtain ⟨r, hr, hy'⟩ := (hs y).mp hcov
          have hxmem : x ∈ state.covered := (hs x).mpr ⟨r, hr, htrans r y x hy' (hsymm x y hy)⟩
          exact hx (by simpa using hxmem)
        · exact hmin r hr y hy
    have hskipped' (y : α) (hy : y ∉ xs) : y ∈ (stepOrbit orbit state x).covered := by
      refine step_covers orbit state x y ?_ hs htrans
      by_cases he : y = x
      · exact Or.inr (he ▸ hrefl x)
      · exact Or.inl (hskipped y (by simp [he, hy]))
    exact ih (stepOrbit orbit state x) (valid_step orbit state x hs) hp.2 hskipped' hmin'

/-- Enumerate one representative per orbit by traversing the finite
domain in increasing order. -/
def orbitRepresentatives (orbit : α → List α) (domain : List α) : List α :=
  (domain.foldl (stepOrbit orbit) ⟨[], ∅⟩).reps

/-- The selected representatives cover the domain and are the minima of
their orbits. -/
theorem orbitRepresentatives_spec (orbit : α → List α)
    (hrefl : ∀ a, a ∈ orbit a)
    (hsymm : ∀ a b, b ∈ orbit a → a ∈ orbit b)
    (htrans : ∀ a b c, b ∈ orbit a → c ∈ orbit b → c ∈ orbit a)
    (domain : List α) (horder : domain.Pairwise (· ≤ ·)) (hfull : ∀ a, a ∈ domain) :
    (∀ x, ∃ r ∈ orbitRepresentatives orbit domain, x ∈ orbit r) ∧
      (∀ r ∈ orbitRepresentatives orbit domain, ∀ y ∈ orbit r, r ≤ y) := by
  exact fold_valid_min orbit hrefl hsymm htrans domain ⟨[], ∅⟩
    (fun x => by simp) horder (fun x hx => (hx (hfull x)).elim)
    (fun _ hr => (List.not_mem_nil hr).elim)

/-- The Boolean visited array and collected representatives for a finite index type. -/
structure DenseOrbitState (n : Nat) where
  /-- The orbit representatives collected at finite positions. -/
  reps : List (Fin n)
  /-- The Boolean coverage flag at every finite position. -/
  covered : Vector Bool n

/-- Set the visited bit of a finite position. -/
def markVisited {n : Nat} (visited : Vector Bool n) (p : Fin n) : Vector Bool n :=
  visited.set p.val true p.isLt

/-- Perform one orbit-enumeration step using the Boolean visited array. -/
def denseStep {n : Nat} (orbit : Fin n → List (Fin n))
    (state : DenseOrbitState n) (p : Fin n) : DenseOrbitState n :=
  if state.covered[p.val]'(p.isLt) then state else
    ⟨p :: state.reps, (orbit p).foldl markVisited state.covered⟩

private theorem dense_marked {n : Nat} (visited : Vector Bool n) (ys : List (Fin n)) (p : Fin n) :
    ((ys.foldl markVisited visited)[p.val]'(p.isLt) = true) ↔ visited[p.val]'(p.isLt) = true ∨ p
      ∈ ys := by
  induction ys generalizing visited with
  | nil => simp
  | cons q ys ih =>
    rw [List.foldl_cons, ih]
    by_cases h : p = q
    · subst q
      simp [markVisited]
    · have hn : q.val ≠ p.val := fun h' => h (Fin.ext h'.symm)
      simp [markVisited, Vector.getElem_set_ne, hn, h]

/-- The dense and hash-based orbit states record the same visited positions and
representatives. -/
def Matches {n : Nat} (d : DenseOrbitState n) (s : OrbitState (Fin n)) : Prop :=
  d.reps = s.reps ∧ ∀ p : Fin n, d.covered[p.val]'(p.isLt) = true ↔ p ∈ s.covered

private theorem dense_step_matches {n : Nat} (orbit : Fin n → List (Fin n))
    (d : DenseOrbitState n) (s : OrbitState (Fin n)) (p : Fin n) (hm : Matches d s) :
    Matches (denseStep orbit d p) (stepOrbit orbit s p) := by
  unfold denseStep stepOrbit
  by_cases hp : d.covered[p.val]'(p.isLt) = true
  · have hs : s.covered.contains p = true := by simpa using (hm.2 p).mp hp
    simp only [hp, hs, ite_true]
    exact hm
  · have hs : s.covered.contains p = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      apply hp
      exact (hm.2 p).mpr (by simpa using he)
    simp only [hp, hs, ite_false, Bool.false_eq_true, Matches]
    refine ⟨congrArg (p :: ·) hm.1, fun q => ?_⟩
    rw [dense_marked, mem_fold_insert, hm.2]

private theorem dense_fold_matches {n : Nat} (orbit : Fin n → List (Fin n))
    (xs : List (Fin n)) (d : DenseOrbitState n) (s : OrbitState (Fin n)) (hm : Matches d s) :
    Matches (xs.foldl (denseStep orbit) d) (xs.foldl (stepOrbit orbit) s) := by
  induction xs generalizing d s with
  | nil => exact hm
  | cons p xs ih => exact ih _ _ (dense_step_matches orbit d s p hm)

/-- Traverse orbits on a finite interval using a bounded array of visited
flags. The list of representatives agrees with the generic traversal. -/
def denseOrbitRepresentatives {n : Nat} (orbit : Fin n → List (Fin n))
    (xs : List (Fin n)) : List (Fin n) :=
  (xs.foldl (denseStep orbit) ⟨[], Vector.replicate n false⟩).reps

theorem denseOrbitRepresentatives_eq {n : Nat} (orbit : Fin n → List (Fin n))
    (xs : List (Fin n)) : denseOrbitRepresentatives orbit xs = orbitRepresentatives orbit xs :=
  (dense_fold_matches orbit xs ⟨[], Vector.replicate n false⟩ ⟨[], ∅⟩
    ⟨rfl, fun p => by simp⟩).1

end EN.Certificate
