/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.SwitchActions.WalkBound

/-!
# Classifying the equality cases in the motion bound

At a positive bound, a tight direction controls the support of an extremizer. The size condition
on all tight directions is necessary and sufficient.
-/

@[expose] public section

namespace DiscreteTheory.Motion
noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A nonzero displacement attaining the prescribed discrepancy count. -/
def tight (A : G → ℤ) (r t : ℕ) (u : G) :=
  u ≠ 0 ∧ (disc A r u).card = t

variable (two : ∀ x : G, x + x = 0)
include two

lemma inside (A : G → ℤ) {u : G} (nz : u ≠ 0) (r : ℕ) {v : G}
    (mem : v ∈ disc A r u) : v ∈ spanAt A u := by
  have eq : flip u (onBlock (spanAt A u) 0) 0 + 0 = u := by
    simp [onBlock, flip]
  have f := forced two A (block_valid A u 0 two) r 0
  rw [eq] at f
  have move := f (Finset.mem_map.mpr ⟨v, mem, rfl⟩)
  have h := (move_flip nz _).mp move
  change onBlock (spanAt A u) 0 (0 + v) = true at h
  simpa only [onBlock, decide_eq_true_eq, zero_add, add_zero] using h

open scoped Classical in
lemma boundary (A : G → ℤ) (r t : ℕ) (sep : ∀ u : G, u ≠ 0 → t ≤ (disc A r u).card)
    (matchSize : ∀ u, tight A r t u → Fintype.card (spanAt A u) = t)
    {π : G → G} (good : Preserves A π) (small : (moved π).card ≤ t)
    {x : G} (hx : π x ≠ x) :
    tight A r t (π x + x) ∧
      ∀ y, π y ≠ y ↔ y + x ∈ spanAt A (π x + x) := by
  let u := π x + x
  have nz : u ≠ 0 := mt (cancel_two two _ _).mp hx
  have lo := sep u nz
  have f := forced two A good r x
  have hi := Finset.card_le_card f
  rw [Finset.card_map] at hi
  have key : tight A r t u := ⟨nz, le_antisymm (hi.trans small) lo⟩
  refine ⟨key, ?_⟩
  let model := moved (flip u (onBlock (spanAt A u) x))
  have sub : (disc A r u).map (Equiv.addLeft x).toEmbedding ⊆ model := by
    intro z hz
    obtain ⟨v, mem, rfl⟩ := Finset.mem_map.mp hz
    apply (move_flip nz _).mpr
    change onBlock (spanAt A u) x (x + v) = true
    simp only [onBlock, decide_eq_true_eq, add_right_comm x v x, two, zero_add]
    exact inside two A nz r mem
  have one := Finset.eq_of_subset_of_card_le f (by rw [Finset.card_map]; exact small.trans lo)
  have other := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_map]
    exact (block_card two _ nz x).le.trans ((matchSize u key).le.trans lo))
  have equal : moved π = model := one.symm.trans other
  intro y
  have hy : y ∈ moved π ↔ y ∈ model := by rw [equal]
  rw [move_flip nz] at hy
  simpa [moved, onBlock] using hy

omit [Fintype G] in
lemma recover_linear (π : G → G) {x : G} {H : AddSubgroup G}
    (shape : ∀ y, π y ≠ y ↔ y + x ∈ H) (a : G) (ha : π a ≠ a) :
    ∀ y, π y ≠ y ↔ y + a ∈ H := by
  intro y
  rw [shape]
  have e (w b : G) : y + w + (b + w) = y + b := by rw [add_add_add_comm, two, add_zero]
  constructor
  · intro h
    simpa only [e] using H.add_mem h ((shape a).mp ha)
  · intro h
    have mem := (shape a).mp ha
    rw [add_comm] at mem
    simpa only [e] using H.add_mem h mem

open scoped Classical in
lemma equal_direction (A : G → ℤ) (r t : ℕ)
    (sep : ∀ u : G, u ≠ 0 → t ≤ (disc A r u).card)
    {u v z : G} (hu : u ≠ 0) (hv : v ≠ 0)
    (size : Fintype.card (spanAt A u) = t) (same : spanAt A u = spanAt A v)
    (hz : z ∈ spanAt A u) (eq : walk A r (z + (u + v)) = walk A r z) : u = v := by
  by_contra different
  let H := spanAt A u
  have i : u ∈ H := AddSubgroup.subset_closure (Or.inl rfl)
  let model := moved (flip u (onBlock H 0))
  have block (w : G) : w ∈ model ↔ w ∈ H := by
    simp only [model, move_flip hu, onBlock, decide_eq_true_eq, add_zero]
  have sub : disc A r (u + v) ⊆ model := by
    intro w hw
    apply (block w).mpr
    by_contra outside
    have a : walk A r (w + u) = walk A r w := by
      by_contra bad
      exact outside (inside two A hu r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bad⟩))
    have b : walk A r (w + u + v) = walk A r (w + u) := by
      by_contra bad
      have mem := inside two A hv r (v := w + u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bad⟩)
      rw [← same] at mem
      exact outside (by simpa only [shift_twice two] using H.add_mem mem i)
    exact (Finset.mem_filter.mp hw).2 (by rw [← add_assoc]; exact b.trans a)
  have reverse := sep (u + v) (mt (cancel_two two _ _).mp different)
  have all := Finset.eq_of_subset_of_card_le sub ((block_card two H hu 0).le.trans
      (size.le.trans reverse))
  have hit : z ∈ disc A r (u + v) := all.symm ▸ (block z).mpr hz
  exact (Finset.mem_filter.mp hit).2 eq

open scoped Classical in
/-- A size test on the tight directions identifies all symmetries moving exactly t points. -/
theorem classification (A : G → ℤ) (r t : ℕ) (pos : 0 < t)
    (sep : ∀ u : G, u ≠ 0 → t ≤ (disc A r u).card)
    (matchSize : ∀ u, tight A r t u → Fintype.card (spanAt A u) = t)
    (π : G → G) :
    Preserves A π ∧ (moved π).card = t ↔
      ∃ u a, tight A r t u ∧ π = flip u (onBlock (spanAt A u) a) := by
  constructor
  · rintro ⟨good, size⟩
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (size.symm ▸ pos : 0 < (moved π).card)
    have live := (Finset.mem_filter.mp hx).2
    obtain ⟨key, shape⟩ := boundary two A r t sep matchSize good size.le live
    refine ⟨π x + x, x, key, ?_⟩
    funext y
    unfold flip
    by_cases hy : π y ≠ y
    · have yes := (shape y).mp hy
      have ok : onBlock (spanAt A (π x + x)) x y = true := by simp [onBlock, yes]
      rw [ite_eq_left ok]
      obtain ⟨key', shape'⟩ := boundary two A r t sep matchSize good size.le hy
      have same : spanAt A (π x + x) = spanAt A (π y + y) := by
        ext z
        have q := (shape (z + x)).symm.trans (recover_linear two π shape' x live (z + x))
        rwa [shift_twice two] at q
      have e := equal_direction two A r t sep key.1 key'.1 (matchSize _ key) same yes (by
        rw [add_comm y x, add_add_add_comm x y, add_comm x, shift_twice two,
          add_comm y, shift_twice two]
        exact walk_invariant two A π good r x y)
      rw [e, add_comm y, shift_twice two]
    · have no : onBlock (spanAt A (π x + x)) x y ≠ true := by
        intro h
        exact hy ((shape y).mpr (by simpa only [onBlock, decide_eq_true_eq] using h))
      rw [ite_eq_right no]
      exact not_ne_iff.mp hy
  · rintro ⟨u, a, key, rfl⟩
    exact ⟨block_valid A u a two, (block_size two A key.1 a).trans (matchSize u key)⟩

open scoped Classical in
/-- No separation condition between the spans is needed. The size test
is necessary as well as sufficient for this list of permutations. -/
theorem exact_test (A : G → ℤ) (r t : ℕ) (pos : 0 < t)
    (sep : ∀ u : G, u ≠ 0 → t ≤ (disc A r u).card) :
    (∀ u, tight A r t u → Fintype.card (spanAt A u) = t) ↔
    (∀ π : G → G, Preserves A π ∧ (moved π).card = t ↔
      ∃ u a, tight A r t u ∧ π = flip u (onBlock (spanAt A u) a)) := by
  refine ⟨classification two A r t pos sep, ?_⟩
  intro all u hu
  have h := (all (flip u (onBlock (spanAt A u) 0))).mpr ⟨u, 0, hu, rfl⟩
  exact (block_size two A hu.1 0).symm.trans h.2

end
end DiscreteTheory.Motion
