/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.SwitchActions.Interpolate

/-!
# An obstruction on independent triples

A failure of additivity and a suitable color discrepancy give a triple whose seven nonempty
subsums and the seven image subsums are nonzero.
-/

@[expose] public section

namespace DiscreteTheory.Motion
noncomputable section

variable {G C : Type*} [AddCommGroup G]

/-- Nonvanishing of all seven nonempty subsums. -/
def free3 (x y z : G) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x + y ≠ 0 ∧ x + z ≠ 0 ∧ y + z ≠ 0 ∧ x + y + z ≠ 0

/-- Failure of interpolation on an independent triple with independent image. -/
def obstruction (A : G → C) (π : G → G) : Prop :=
  ∃ x y z, free3 x y z ∧ free3 (π x) (π y) (π z) ∧ ¬ fits A π x y z

variable (two : ∀ x : G, x + x = 0)
include two

omit two in
lemma free_cosets {H : AddSubgroup G} {x y z : G}
    (hx : x ∉ H) (hy : y ∉ H) (hz : z ∉ H)
    (ht : x + y + z ∈ H) (nz : x + y + z ≠ 0) : free3 x y z := by
  have point (a : G) (h : a ∉ H) : a ≠ 0 := fun e => h (e.symm ▸ H.zero_mem)
  refine ⟨point _ hx, point _ hy, point _ hz, ?_, ?_, ?_, nz⟩
  · intro e
    exact hz (by rwa [e, zero_add] at ht)
  · intro e
    exact hy (by rwa [add_right_comm, e, zero_add] at ht)
  · intro e
    exact hx (by rwa [add_assoc, e, add_zero] at ht)

omit two in
lemma invariant_add (H : AddSubgroup G) {f : G → Bool}
    (per : ∀ d ∈ H, ∀ r, f (r + d) = f r)
    (u x : G) {d : G} (hd : d ∈ H) : flip u f (x + d) = flip u f x + d := by
  by_cases e : f x = true <;> simp [flip, per d hd, e, add_right_comm x d u]

lemma jump {u : G} (f : G → Bool) (x y : G)
    (diff : flip u f (x + y) ≠ flip u f x + flip u f y) :
    flip u f x + flip u f y + flip u f (x + y) = u := by
  have pair {p q : G} (h : p ≠ q) (hp : p = x + y ∨ p = x + y + u)
      (hq : q = x + y ∨ q = x + y + u) : q + p = u := by
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact (h rfl).elim
    · rw [add_right_comm _ u, two, zero_add]
    · rw [← add_assoc, two, zero_add]
    · exact (h rfl).elim
  apply pair diff
  · unfold flip
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · cases a : f x <;> cases b : f y <;>
      simp [flip, a, b, add_right_comm x u y, add_assoc, add_add_add_comm x u y u, two]

lemma jump_cosets (A : G → C) (u : G) (f : G → Bool)
    (per : ∀ d ∈ spanAt A u, ∀ r, f (r + d) = f r) (zero : f 0 = false)
    {x y : G} (diff : flip u f (x + y) ≠ flip u f x + flip u f y) :
    x ∉ spanAt A u ∧ y ∉ spanAt A u ∧ x + y ∉ spanAt A u := by
  have fixed {d : G} (mem : d ∈ spanAt A u) : flip u f d = d := by
    simpa [flip, zero] using invariant_add (spanAt A u) per u 0 mem
  refine ⟨fun hx => diff ?_, fun hy => diff ?_, fun h => diff ?_⟩
  · rw [fixed hx, add_comm x y, invariant_add _ per _ _ hx, add_comm]
  · rw [fixed hy, invariant_add _ per _ _ hy]
  · rw [fixed h]
    have e := period_pair two per h
    cases a : f x <;> simp [flip, e, a, add_add_add_comm x u y u, two]

omit two in
lemma same_side (H : AddSubgroup G) {a b : G} (hb : b ∈ H) :
    a + b ∈ H ↔ a ∈ H := by
  exact ⟨fun h => by simpa using H.sub_mem h hb, fun h => H.add_mem h hb⟩

open scoped Classical in
lemma fail_from_pair [Fintype G] (A : G → C) (u : G) (f : G → Bool)
    (per : ∀ d ∈ spanAt A u, ∀ r, f (r + d) = f r) (zero : f 0 = false)
    (size : 2 < Fintype.card (spanAt A u)) {x y : G}
    (diff : flip u f (x + y) ≠ flip u f x + flip u f y) :
    obstruction A (flip u f) := by
  let H := spanAt A u
  have hu : u ∈ H := AddSubgroup.subset_closure (Or.inl rfl)
  let π := flip u f
  obtain ⟨h, hh, nz, ne, change⟩ := spot two A u size
  let z := x + y + h
  have hsum : x + y + z = h := by unfold z; rw [← add_assoc, two, zero_add]
  have isumm : π x + π y + π z = h + u := by
    unfold π z
    rw [invariant_add _ per u _ hh, ← add_assoc, jump two f x y diff, add_comm]
  have ⟨hx, hy, s⟩ := jump_cosets two A u f per zero diff
  have hz : z ∉ H := mt (same_side H (a := x + y) hh).mp s
  have non {v : G} (out : v ∉ H) : π v ∉ H := by
    unfold π flip
    split
    · exact mt (same_side H hu).mp out
    · exact out
  refine ⟨x, y, z, free_cosets hx hy hz (by rw [hsum]; exact hh) (by rwa [hsum]),
    free_cosets (non hx) (non hy) (non hz) ?_ ?_, ?_⟩
  · rw [isumm]; exact H.add_mem hh hu
  · rw [isumm]; exact mt (cancel_two two h u).mp ne
  · rintro ⟨L, valid, add, a, b, c⟩
    have fix0 := add 0 0
    rw [zero_add, two] at fix0
    have move : L h = h + u := by
      calc
          L h = L (x + y + z) := congrArg L hsum.symm
          _ = h + u := by rw [add, add, a, b, c]; exact isumm
    have same := valid.2 h 0
    exact change (by simpa only [move, fix0, add_zero] using same)

open scoped Classical in
/-- The triple obstruction detects nonadditivity when the subgroup has more than two points. -/
theorem independent_test [Fintype G] (A : G → C) {u : G} (nz : u ≠ 0)
    (f : G → Bool) (valid : Preserves A (flip u f)) (fix0 : flip u f 0 = 0) :
    obstruction A (flip u f) ↔
      2 < Fintype.card (spanAt A u) ∧
        ¬ (∀ a b, flip u f (a + b) = flip u f a + flip u f b) := by
  have per := (criterion two A u f).mp valid
  have zero : f 0 = false := by
    cases e : f 0
    · rfl
    · simp [flip, e, nz] at fix0
  constructor
  · rintro ⟨x, y, z, h, i, bad⟩
    obtain ⟨m, e⟩ := bad_triple two (inferInstance : Fintype G) A u f per zero bad
    have a := h.2.2.2.2.2.2
    have b := i.2.2.2.2.2.2
    rw [e] at b
    have mem : u ∈ spanAt A u := AddSubgroup.subset_closure (Or.inl rfl)
    exact ⟨big_block _ mem m nz a (mt (cancel_two two _ _).mpr b),
      fun add => bad ⟨_, valid, add, rfl, rfl, rfl⟩⟩
  · rintro ⟨size, notadd⟩
    by_contra no
    exact notadd (fun x y => by
      by_contra diff
      exact no (fail_from_pair two A u f per zero size diff))

end
end DiscreteTheory.Motion
