/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicPeriodicComponentPartition
public import LeanPool.NoisyCubicShell.U1.CubicWrappingAggregate

/-! # Cubic Periodic Wrap Cover -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section

theorem torusSyndromeMass_active_card (N : ℕ) [NeZero N] (s : TorusCheckPair N) :
    torusSyndromeMass N s = (torusActiveSet N s).card := by
  classical
  have hbit (b : F₂) : b ≠ 0 ↔ b = 1 := by decide +revert
  have hs (a : TorusSpin N) :
    (∑ p : TorusSite N, if a (-p) = 1 then 1 else 0) =
      (univ.filter (fun p => a p = 1)).card :=
    by
    rw [card_filter]
    exact Fintype.sum_equiv (Equiv.neg (TorusSite N)) _ _ (fun _ => rfl)
  rw [torusActiveSet, card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [torusTypedBit, Bool.false_eq_true, ite_true, ite_false, hbit, hs]
  exact Nat.add_comm _ _

/-- The union mass of genuinely distinct components is the sum of their masses. -/
theorem torusBitmap_union_mass (N : ℕ) [NeZero N] (S : Finset (Finset (TypedTorusCheck N)))
    (hS : (S : Set (Finset (TypedTorusCheck N))).Pairwise Disjoint) :
    torusSyndromeMass N (torusTypedBitmap N (S.biUnion id)) = ∑ U ∈ S, U.card :=
  by
  rw [torusSyndromeMass_active_card, torusActiveSet_bitmap]
  exact card_biUnion hS

theorem torusBitmap_contained (N : ℕ) [NeZero N] (U : Finset (TypedTorusCheck N))
    (s : TorusCheckPair N) (hU : U ⊆ torusActiveSet N s) :
    syndromeContained N (torusTypedBitmap N U) s := by
  classical
  have hbit (b : F₂) : b ≠ 0 ↔ b = 1 := by decide +revert
  constructor <;> intro p hp
  · have hm : (false, -p) ∈ U := by
      by_contra hn
      simp [torusTypedBitmap, hn] at hp
    have hc := (mem_filter.mp (hU hm)).2
    simpa [torusTypedBit, hbit] using hc
  · have hm : (true, -p) ∈ U := by
      by_contra hn
      simp [torusTypedBitmap, hn] at hp
    have hc := (mem_filter.mp (hU hm)).2
    simpa [torusTypedBit, hbit] using hc

/-- A possible wrapped contour support of mass at least the designated cutoff. -/
abbrev TorusLargeSpec (N : ℕ) (ell : ℕ) :=
  { U : Finset (TypedTorusCheck N) //
    ell ≤ U.card ∧
      ∃ a ∈ U,
        ∀ b ∈ U,
          Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ shortTorusCheckEdge N x y) a b }

noncomputable instance (N : ℕ) [NeZero N] (ell : ℕ) : Fintype (TorusLargeSpec N ell) :=
  Fintype.ofFinite _

/-- A spin configuration is bad if its actual graph has a component reaching the cutoff. -/
def hasLargeTorusComponent (N : ℕ) [NeZero N] (ell : ℕ) (q : TorusSpin N) : Prop :=
  ∃ U ∈ torusAllComponents N (torusSyndrome N q), ell ≤ U.card

/-- Exact wrap-event bound on the actual finite torus, with no abstract event cover:
the uniquely partitioned large components make a realizable union, and its mass
is the sum of the component masses. The remaining finite sum counts possible
large supports, not weights of already-occurring individual components. -/
theorem torus_native_wrapping_bound (N : ℕ) [NeZero N] (ell : ℕ) (hell : 2 * ell + 1 ≤ N)
    (u : ℝ) (hu : 0 ≤ u) :
    finiteEventMass (torusSyndromeLaw N u) (hasLargeTorusComponent N ell) ≤
      Real.exp (∑ I : TorusLargeSpec N ell, u ^ I.val.card) - 1 :=
  by
  classical
  let unionOf (S : Finset (TorusLargeSpec N ell)) :=
    torusTypedBitmap N ((S.image Subtype.val).biUnion id)
  apply torus_wrapping_union_bound N u hu (fun I : TorusLargeSpec N ell => I.val.card) unionOf
  intro q hq
  let s := torusSyndrome N q
  let large := (torusAllComponents N s).filter (fun U => ell ≤ U.card)
  have hs (U : ↥large) :
    ∃ a ∈ U.val,
      ∀ b ∈ U.val,
        Relation.ReflTransGen (fun x y => x ∈ U.val ∧ y ∈ U.val ∧ shortTorusCheckEdge N x y) a
          b :=
    by
    have hh : U.val ∈ torusAllComponents N s := (mem_filter.mp U.property).1
    obtain ⟨a, ha, he⟩ := mem_image.mp hh
    rw [← he]
    exact ⟨a, torusComponent_root_of_active N s a ha, torusComponent_is_short_connected N s a⟩
  let e : ↥large → TorusLargeSpec N ell := fun U =>
    ⟨U.val, (mem_filter.mp U.property).2, hs U⟩
  let C := large.attach.image e
  have hC : C.image Subtype.val = large := by
    ext x
    constructor
    · intro hx
      obtain ⟨I, hI, rfl⟩ := mem_image.mp hx
      obtain ⟨U, _, rfl⟩ := mem_image.mp hI
      exact U.property
    · intro hx
      exact mem_image.mpr ⟨e ⟨x, hx⟩, mem_image.mpr ⟨⟨x, hx⟩, mem_attach _ _, rfl⟩, rfl⟩
  have hdisj : (↑large : Set (Finset (TypedTorusCheck N))).Pairwise Disjoint :=
    fun U hU V hV hUV =>
    torusAllComponents_disjoint N s (mem_filter.mp hU).1 (mem_filter.mp hV).1 hUV
  obtain ⟨U, hU, hu⟩ := hq
  have hU' : U ∈ large := mem_filter.mpr ⟨hU, hu⟩
  have hNE : C.Nonempty := ⟨e ⟨U, hU'⟩, mem_image.mpr ⟨⟨U, hU'⟩, mem_attach _ _, rfl⟩⟩
  refine ⟨C, hNE, ?_, ?_, ?_⟩
  · dsimp [unionOf]
    rw [hC, ← torusBitmap_sum_disjoint N large hdisj]
    exact torusLargeComponents_realizable N q ell hell
  · dsimp [unionOf]
    rw [hC, torusBitmap_union_mass N large hdisj, ← hC]
    rw [sum_image (f := fun U : Finset (TypedTorusCheck N) => U.card)
        Subtype.val_injective.injOn]
  · dsimp [unionOf]
    rw [hC]
    apply torusBitmap_contained
    rw [← torusAllComponents_union N s]
    exact biUnion_subset_biUnion_of_subset_left _ (filter_subset _ _)

end
end U1.Chi
