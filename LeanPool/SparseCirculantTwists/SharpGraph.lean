/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.General

/-!
# Hamming graphs as Cayley graphs

Every nonzero move on one coordinate is a generator. For the binary
alphabet these are exactly the standard unit vectors.
-/

@[expose] public section

noncomputable section

namespace Twist.Sharp

/-- The product of `k` cyclic groups of order `p`, used as the vertex set of a Hamming graph. -/
abbrev Cube (p k : ℕ) := Fin k → ZMod p

variable {p k : ℕ}

/-- Place a scalar at one coordinate and zero elsewhere. -/
def axis (i : Fin k) (a : ZMod p) : Cube p k := Pi.single i a

@[simp] theorem axis_same (i : Fin k) (a : ZMod p) : axis i a i = a := by
  simp [axis]

theorem axis_ne {i j : Fin k} (h : j ≠ i) (a : ZMod p) : axis i a j = 0 := by
  simp [axis, h]

@[simp] theorem axis_zero (i : Fin k) : axis i (0 : ZMod p) = 0 := by
  simp [axis]

theorem axis_add (i : Fin k) (a b : ZMod p) :
    axis i (a + b) = axis i a + axis i b := by
  ext j
  by_cases hj : j = i
  · simp [hj]
  simp [axis_ne hj]

theorem axis_sub (i : Fin k) (a b : ZMod p) :
    axis i (a - b) = axis i a - axis i b := by
  rw [eq_sub_iff_add_eq, ← axis_add, sub_add_cancel]

theorem axis_neg (i : Fin k) (a : ZMod p) :
    axis i (-a) = -axis i a := by
  simpa only [zero_sub, axis_zero] using axis_sub i 0 a

theorem sum_axis (u : Cube p k) : ∑ i, axis i (u i) = u := by
  ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · exact axis_same _ _
  · exact fun i _ hi => axis_ne (Ne.symm hi) _
  · simp

variable [NeZero p]

/-- Jump set of the Hamming graph on k coordinates over ZMod p. -/
def jumps (p k : ℕ) [NeZero p] : Finset (Cube p k) :=
  (Finset.univ ×ˢ (Finset.univ.erase (0 : ZMod p))).image
    (fun z : Fin k × ZMod p => axis z.1 z.2)

theorem mem_jumps {u : Cube p k} :
    u ∈ jumps p k ↔ ∃ i a, a ≠ 0 ∧ axis i a = u := by
  simp [jumps]

theorem neg_mem {u : Cube p k} (h : u ∈ jumps p k) : -u ∈ jumps p k := by
  obtain ⟨i, a, ha, rfl⟩ := mem_jumps.mp h
  exact mem_jumps.mpr ⟨i, -a, neg_ne_zero.mpr ha, axis_neg i _⟩

theorem ne_zero_of_mem {u : Cube p k} (h : u ∈ jumps p k) : u ≠ 0 := by
  obtain ⟨i, a, ha, rfl⟩ := mem_jumps.mp h
  intro e
  exact ha (by simpa using congrFun e i)

theorem axis_injOn : Set.InjOn (fun z : Fin k × ZMod p => axis z.1 z.2)
    ((Finset.univ ×ˢ (Finset.univ.erase (0 : ZMod p)) : Finset (Fin k × ZMod p)) : Set _) := by
  rintro ⟨i, a⟩ ha ⟨j, b⟩ _ he
  have hn : a ≠ 0 := by simpa using ha
  change axis i a = axis j b at he
  have e := congrFun he i
  have h : i = j := by
    by_contra h
    rw [axis_same, axis_ne h] at e
    exact hn e
  subst j
  rw [axis_same, axis_same] at e
  exact Prod.ext rfl e

theorem adj_iff {u v : Cube p k} :
    (cayley (jumps p k)).Adj u v ↔ u - v ∈ jumps p k := by
  rw [cayley, SimpleGraph.fromRel_adj]
  exact ⟨fun h => h.2.elim id (fun e => by simpa only [neg_sub] using neg_mem e),
    fun h => ⟨sub_ne_zero.mp (ne_zero_of_mem h), Or.inl h⟩⟩

theorem neighbors : (cayley (jumps p k)).neighborFinset 0 = jumps p k := by
  ext a
  rw [SimpleGraph.mem_neighborFinset, adj_iff, zero_sub]
  exact ⟨fun h => by simpa using neg_mem h, neg_mem⟩

theorem degree : (cayley (jumps p k)).degree 0 = k * (p - 1) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighbors, jumps,
    Finset.card_image_of_injOn axis_injOn, Finset.card_product, Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ, Finset.card_univ, Fintype.card_fin, ZMod.card]

theorem card : Fintype.card (Cube p k) = p ^ k := by
  change Fintype.card (Fin k → ZMod p) = _
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

theorem connected : (cayley (jumps p k)).Connected := by
  let G := cayley (jumps p k)
  have reach (u : Cube p k) (s : Finset (Fin k)) :
      G.Reachable 0 (∑ i ∈ s, axis i (u i)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      by_cases h : u i = 0
      · simpa [h] using ih
      refine ih.trans (SimpleGraph.Reachable.symm (SimpleGraph.Adj.reachable ?_))
      rw [adj_iff, add_sub_cancel_right]
      exact mem_jumps.mpr ⟨_, _, h, rfl⟩
  have all (u : Cube p k) : G.Reachable 0 u := by simpa [sum_axis] using reach u Finset.univ
  exact ⟨fun u v => (all u).symm.trans (all v)⟩

end Twist.Sharp
