/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexFlips

/-!
# Geometric tests for one or two flips

The proof of the pair test uses a separating linear form of smallest
support on the punctures. If it sees their vector sum, two support
entries can be cancelled at once, a contradiction.
-/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable {T F : Finset V}

theorem flip_span_test (S : Finset V) :
    Submodule.span (ZMod 2) (↑S : Set V) = ⊤ ↔
      ∀ b : Form V, (∀ x ∈ S, b x = 0) → b = 0 := by
  constructor
  · intro top b vac
    have sub : Submodule.span (ZMod 2) (↑S : Set V) ≤ LinearMap.ker b :=
      Submodule.span_le.mpr fun x hx => vac x hx
    rw [top] at sub
    exact LinearMap.ext fun x => sub (show x ∈ (⊤ : Submodule (ZMod 2) V) from trivial)
  · intro test
    by_contra h
    obtain ⟨b, ne, ker⟩ := Submodule.exists_le_ker_of_lt_top _
      (lt_of_le_of_ne le_top h)
    exact ne (test b fun _ hx => ker (Submodule.subset_span hx))

open Classical in
/-- Every deletion of fewer than |F| punctures must leave the other
punctures and F spanning. This assertion uses no rank hypothesis. -/
theorem flip_cut_iff_span :
    (∀ b : Form V, b ≠ 0 → (∀ x ∈ F, b x = 0) →
      F.card ≤ (T.filter fun x => b x ≠ 0).card) ↔
    ∀ D ⊆ T, D.card < F.card →
      Submodule.span (ZMod 2) (↑((T \ D) ∪ F) : Set V) = ⊤ := by
  constructor
  · intro test D _ short
    apply (flip_span_test _).mpr
    intro b zero
    by_contra ne
    have h := test b ne fun _ hx => zero _ (mem_union.mpr (Or.inr hx))
    have incl : T.filter (fun x => b x ≠ 0) ⊆ D := by
      intro x hx
      obtain ⟨ht, nz⟩ := mem_filter.mp hx
      by_contra e
      exact nz (zero x (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨ht, e⟩))))
    exact short.not_ge (h.trans (card_le_card incl))
  · intro test b ne vac
    by_contra! short
    have top := test _ (filter_subset _ _) short
    apply ne
    apply (flip_span_test _).mp top b
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨ht, e⟩ := mem_sdiff.mp h
      by_contra nz
      exact e (mem_filter.mpr ⟨ht, nz⟩)
    · exact vac x h

private theorem flip_support_sum (T : Finset V) (b : Form V) :
    b (∑ x ∈ T, x) = ∑ x ∈ T.filter (fun u => b u ≠ 0), b x := by
  rw [map_sum]
  symm
  apply sum_subset (filter_subset _ _)
  intro x hx absent
  by_contra h
  exact absent (mem_filter.mpr ⟨hx, h⟩)

open Classical in
/-- If all nonzero forms vanishing on a pair meet T in at least two
nonzero evaluations, every prescribed pair of elements of T is the
exact support of one of these forms. -/
theorem flip_pair_support (fewT : T.card < Module.finrank (ZMod 2) V)
    (two : F.card = 2)
    (good : ∀ b : Form V, b ≠ 0 → (∀ x ∈ F, b x = 0) →
      F.card ≤ (T.filter fun x => b x ≠ 0).card)
    {x y : V} (hx : x ∈ T) (hy : y ∈ T) (ne : x ≠ y) :
    ∃ c : Form V, (∀ v ∈ F, c v = 0) ∧ T.filter (fun v => c v ≠ 0) = {x, y} := by
  have pair : ({x, y} : Finset V) ⊆ T := by
    intro v hv
    rcases mem_insert.mp hv with e | e
    · exact e.symm ▸ hx
    · exact (mem_singleton.mp e).symm ▸ hy
  have small : ((T \ {x, y}) ∪ F).card < Module.finrank (ZMod 2) V := by
    have sz := card_le_card pair
    rw [card_pair ne] at sz
    apply (card_union_le _ _).trans_lt
    rw [card_sdiff_of_subset pair, card_pair ne]
    omega
  obtain ⟨c, nz, vac⟩ := flip_annihilator small
  have off (v) (hv : v ∈ F) : c v = 0 := vac _ (mem_union.mpr (Or.inr hv))
  refine ⟨c, off, eq_of_subset_of_card_le ?_ ?_⟩
  · intro v hv
    obtain ⟨ht, on⟩ := mem_filter.mp hv
    by_contra out
    exact on (vac _ (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨ht, out⟩))))
  · exact (card_pair ne).le.trans (two.ge.trans (good c nz off))

/-- In the binary case the sum of all punctures must belong to the
span of the flipped pair. -/
theorem flip_pair_sum (fewT : T.card < Module.finrank (ZMod 2) V)
    (two : F.card = 2)
    (good : ∀ b : Form V, b ≠ 0 → (∀ x ∈ F, b x = 0) →
      F.card ≤ (T.filter fun x => b x ≠ 0).card) :
    ∑ x ∈ T, x ∈ Submodule.span (ZMod 2) (↑F : Set V) := by
  classical
  by_contra outside
  let H (b : Form V) := T.filter fun x => b x ≠ 0
  have exists_size : ∃ n : ℕ, ∃ b : Form V, b (∑ x ∈ T, x) ≠ 0 ∧
      (∀ v ∈ F, b v = 0) ∧ (H b).card = n := by
    obtain ⟨b, nb, ker⟩ := Submodule.exists_le_ker_of_notMem outside
    exact ⟨_, b, nb, fun _ hx => ker (Submodule.subset_span hx), rfl⟩
  obtain ⟨b, nb, off, sz⟩ := Nat.find_spec exists_size
  have bn : b ≠ 0 := fun h => nb (by rw [h]; rfl)
  have size : 1 < (H b).card := by
    have h : F.card ≤ (H b).card := good b bn off
    omega
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp size
  obtain ⟨tx, bx⟩ := mem_filter.mp hx
  obtain ⟨ty, by'⟩ := mem_filter.mp hy
  obtain ⟨c, offc, pair⟩ := flip_pair_support fewT two good tx ty ne
  have cx : c x ≠ 0 := (mem_filter.mp (show x ∈ H c by rw [show H c = {x, y} from pair]; simp)).2
  have cy : c y ≠ 0 := (mem_filter.mp (show y ∈ H c by rw [show H c = {x, y} from pair]; simp)).2
  have unit : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
  have cs : c (∑ x ∈ T, x) = 0 := by
    rw [flip_support_sum, pair, sum_pair ne, unit _ cx, unit _ cy, add_own]
  have minSize : Nat.find exists_size ≤ (H (b + c)).card :=
    Nat.find_min' exists_size ⟨b + c, by rw [LinearMap.add_apply, cs, add_zero]; exact nb,
      fun v hv => by rw [LinearMap.add_apply, off v hv, offc v hv, add_zero], rfl⟩
  have cut : H (b + c) ⊆ (H b).erase x := by
    intro v hv
    obtain ⟨tv, on⟩ := mem_filter.mp hv
    refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨tv, ?_⟩⟩
    · intro e
      apply on
      rw [e, LinearMap.add_apply, unit _ bx, unit _ cx, add_own]
    · intro z
      have nc : c v ≠ 0 := by
        intro zz
        exact on (by rw [LinearMap.add_apply, z, zz, add_zero])
      have atPair : v ∈ ({x, y} : Finset V) := by
        rw [← pair]
        exact mem_filter.mpr ⟨tv, nc⟩
      rcases mem_insert.mp atPair with h | h
      · exact bx (h ▸ z)
      · exact by' (mem_singleton.mp h ▸ z)
  have h := card_le_card cut
  rw [card_erase_of_mem hx] at h
  omega

open Classical in
/-- A binary pair meets the cut criterion exactly when T and F span
together and the vector sum of T belongs to the span of F. -/
theorem flip_pair_criterion (fewT : T.card < Module.finrank (ZMod 2) V)
    (two : F.card = 2) :
    (∀ b : Form V, b ≠ 0 → (∀ x ∈ F, b x = 0) →
      F.card ≤ (T.filter fun x => b x ≠ 0).card) ↔
    Submodule.span (ZMod 2) (↑(T ∪ F) : Set V) = ⊤ ∧
      ∑ x ∈ T, x ∈ Submodule.span (ZMod 2) (↑F : Set V) := by
  constructor
  · intro good
    refine ⟨?_, flip_pair_sum fewT two good⟩
    simpa only [sdiff_empty] using
      flip_cut_iff_span.mp good ∅ (empty_subset _) (by rw [card_empty, two]; decide)
  · rintro ⟨top, inside⟩ b ne vac
    have positive : 0 < (T.filter fun x => b x ≠ 0).card := by
      by_contra! zero
      have emp := filter_eq_empty_iff.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero zero))
      apply ne
      apply (flip_span_test _).mp top b
      intro x hx
      rcases mem_union.mp hx with t | f
      · exact not_not.mp (emp t)
      · exact vac _ f
    have sub : Submodule.span (ZMod 2) (↑F : Set V) ≤ LinearMap.ker b :=
      Submodule.span_le.mpr fun x hx => vac x hx
    have zero : b (∑ x ∈ T, x) = 0 := sub inside
    by_contra! short
    obtain ⟨x, sing⟩ := card_eq_one.mp (show (T.filter fun x => b x ≠ 0).card = 1 by omega)
    rw [flip_support_sum, sing, sum_singleton] at zero
    exact (mem_filter.mp (show x ∈ T.filter (fun u => b u ≠ 0) by rw [sing]; simp)).2 zero

variable [Fintype V] {I : Type*} [Fintype I] {g : I → V}
variable {y : I → ZMod 2} {a : Form V} {q : ℕ}

open Classical in
/-- A single flip works exactly when it completes the punctures to a
spanning set. -/
theorem flip_one_span_iff (pg : projective g)
    (len : (missing g).card + 1 + 2 * q = Fintype.card I)
    (inc : F ⊆ univ.image g) (one : F.card = 1)
    (flip : ∀ i, y i = a (g i) ↔ g i ∈ F) :
    reaches g q y ↔ Submodule.span (ZMod 2) (↑(missing g ∪ F) : Set V) = ⊤ := by
  rw [flip_reaches_iff pg len inc (by omega) flip, flip_cut_iff_span]
  constructor
  · intro h
    simpa only [sdiff_empty] using h ∅ (empty_subset _) (by rw [card_empty, one]; decide)
  · intro top D _ short
    rw [card_eq_zero.mp (show D.card = 0 by omega), sdiff_empty]
    exact top

open Classical in
/-- The two finite geometric tests for a flipped pair. -/
theorem flip_two_span_iff (pg : projective g)
    (len : (missing g).card + 1 + 2 * q = Fintype.card I)
    (fewT : (missing g).card < Module.finrank (ZMod 2) V)
    (inc : F ⊆ univ.image g) (two : F.card = 2)
    (flip : ∀ i, y i = a (g i) ↔ g i ∈ F) :
    reaches g q y ↔
      Submodule.span (ZMod 2) (↑(missing g ∪ F) : Set V) = ⊤ ∧
      ∑ x ∈ missing g, x ∈ Submodule.span (ZMod 2) (↑F : Set V) :=
  (flip_reaches_iff pg len inc (by omega) flip).trans (flip_pair_criterion fewT two)

end
end ThreeWeight.General.IntegralWalsh
