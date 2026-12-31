/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterSegmentIndex

/-!
# Closed segments of alternating trails

A repeated vertex at equal parity closes one even subtrail. Two
interleaved repetitions at opposite parities close a subtrail by
joining a forward segment to a reversed disjoint segment.
-/

@[expose] public section
namespace TraceCounter
variable {n : Nat} {G H : Graph n} {W : Walk n}

/-- Retain precisely the edge indices i through j-1. -/
theorem evenSegment (h : Trail G H W) {i j : Nat} (lt : i < j)
    (bound : j ≤ W.edges.length) (eq : walkAt W i = walkAt W j)
    (par : i%2 = j%2) :
    ∃ V : Walk n, Trail G H V ∧ V.edges ⊆ W.edges ∧ V.edges.length = j-i := by
  let v := fun k => walkAt W (i+k)
  let f := fun k => i+k
  refine ⟨closeWord (j-i) v,selectedTrail h (j-i) i v f (by omega) (by omega) ?_ ?_ ?_ ?_ ?_⟩
  · unfold v
    rw [show i+(j-i) = j by omega,Nat.add_zero,eq]
  · intro k hk
    unfold f
    omega
  · intro k l _ _ z
    unfold f at z
    omega
  · intro _ _
    rfl
  · intro _ _
    rfl

/-- Traverse [a,b) and then [c,d) backwards. The entry from d to d-1
has the phase of b, and the exit at c is the same vertex as a. -/
theorem crossingSegment (h : Trail G H W) {a b c d : Nat}
    (ab : a < b) (bc : b < c) (cd : c < d) (bound : d ≤ W.edges.length)
    (ac : walkAt W a = walkAt W c) (bd : walkAt W b = walkAt W d)
    (acOdd : a%2 ≠ c%2) (bdOdd : b%2 ≠ d%2) :
    ∃ V : Walk n, Trail G H V ∧ V.edges ⊆ W.edges ∧ V.edges.length = b-a+(d-c) := by
  let k := b-a
  let m := k+(d-c)
  let v := fun i => if i < k then walkAt W (a+i) else walkAt W (d-(i-k))
  let f := fun i => if i < k then a+i else d-(i-k)-1
  have len : a+k = b := by unfold k; omega
  have span : m = k+(d-c) := rfl
  have first (i : Nat) (hi : i ≤ k) : v i = walkAt W (a+i) := by
    by_cases q : i < k
    · exact ite_eq_left q
    unfold v
    rw [ite_eq_right q,show d-(i-k) = d by omega,show a+i = b by omega,bd]
  have last (i : Nat) (hi : k ≤ i) : v i = walkAt W (d-(i-k)) :=
    ite_eq_right (Nat.not_lt.mpr hi)
  refine ⟨closeWord m v,selectedTrail h m a v f (by omega) (by omega) ?_ ?_ ?_ ?_ ?_⟩
  · rw [last m (by omega),first 0 (Nat.zero_le _),
        show d-(m-k) = c by omega,Nat.add_zero,ac]
  · intro i hi
    unfold f
    split <;> omega
  · intro i j hi hj e
    unfold f at e
    split at e <;> split at e <;> omega
  · intro i hi
    unfold f
    split <;> omega
  · intro i hi
    by_cases q : i < k
    · have u : f i = a+i := ite_eq_left q
      rw [first i (by omega),first (i+1) (by omega),u,Nat.add_assoc]
    · have u : f i = d-(i-k)-1 := ite_eq_right q
      rw [last i (by omega),last (i+1) (by omega),edge_comm,
          show d-(i+1-k) = f i by omega,show d-(i-k) = f i+1 by omega]

end TraceCounter
