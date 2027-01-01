/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.IndependentDominationExtremal.Basic

/-!
# Mantel's bound for an induced subgraph

The maximum is taken over the full vertex type. The degree of a vertex
counts only its neighbors in the predicate `S`. This choice also works
for the empty predicate and does not require a vertex of `S`.
-/

namespace MaxInd

variable {V : Type}

/-- Ordered adjacent pairs with both endpoints in `S`. -/
@[expose] public noncomputable def arcs (L : List V) (H : V → V → Prop)
    (S : V → Prop) : Nat :=
  tot L (fun x => gate (S x) (sz L (fun y => S y ∧ H x y)))

/-- Expanding the square leaves the square of the nonnegative gap. -/
private theorem bipartiteBound (a b : Nat) :
    2 * (a * b + b * a) ≤ (a + b) * (a + b) := by
  rcases Nat.le_total a b with h | h
  · have e : b = a + (b - a) := by omega
    rw [e]
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  · have e : a = b + (a - b) := by omega
    rw [e]
    simp only [Nat.mul_add, Nat.add_mul]
    omega

/-- In a triangle-free symmetric relation, twice the ordered edge count
is at most the square of the number of vertices. Each occurrence of a
vertex in `L` has its own weight, so no no-duplicates premise is needed. -/
public theorem mantel (L : List V) (hc : ∀ x, x ∈ L) (seed : V)
    (H : V → V → Prop) (hs : ∀ x y, H x y → H y x)
    (ht : ∀ x y z, H x y → H x z → ¬ H y z) (S : V → Prop) :
    2 * arcs L H S ≤ sz L S * sz L S := by
  let f := fun x => sz L (fun y => S y ∧ H x y)
  obtain ⟨v, hv⟩ := exists_max L hc seed f
  let N := fun x => S x ∧ H v x
  let C := fun x => S x ∧ ¬ H v x
  let a := sz L N
  let b := sz L C
  have hab : a + b = sz L S := sz_split L S (H v)
  -- The neighbors of v form an independent set. Thus the neighbors
  -- in S of any such vertex all belong to the complementary part C.
  have hb : ∀ x, H v x → f x ≤ b := by
    intro x hx
    change sz L (fun y => S y ∧ H x y) ≤ sz L (fun y => S y ∧ ¬ H v y)
    apply sz_mono
    intro y hy
    exact ⟨hy.1, ht x v y (hs v x hx) hy.2⟩
  have hsum : arcs L H S ≤ a * b + b * a := by
    calc
      arcs L H S ≤ tot L (fun x => gate (N x) b + gate (C x) a) := by
        unfold arcs
        apply tot_mono
        intro x
        change gate (S x) (f x) ≤ gate (N x) b + gate (C x) a
        by_cases hx : S x
        · by_cases hxv : H v x
          · have hn : N x := ⟨hx, hxv⟩
            have hnc : ¬ C x := fun h => h.2 hxv
            rw [gate_yes hx, gate_yes hn, gate_no hnc, Nat.add_zero]
            exact hb x hxv
          · have hnn : ¬ N x := fun h => hxv h.2
            have hcx : C x := ⟨hx, hxv⟩
            rw [gate_yes hx, gate_no hnn, gate_yes hcx, Nat.zero_add]
            exact hv x
        · rw [gate_no hx]
          exact Nat.zero_le _
      _ = a * b + b * a := by rw [tot_add, tot_gate, tot_gate]
  calc
    2 * arcs L H S ≤ 2 * (a * b + b * a) := Nat.mul_le_mul_left 2 hsum
    _ ≤ (a + b) * (a + b) := bipartiteBound a b
    _ = sz L S * sz L S := by rw [hab]

end MaxInd
