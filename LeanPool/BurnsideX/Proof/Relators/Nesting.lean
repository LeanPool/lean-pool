/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Powers.CyclicCanonical

/-!
# Relator nesting from finite-stage hypotheses

These proofs use explicit earlier-rank core laws. They do not import the
global rank-realization theorem.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A positive-rank relator's specified n-th root is cyclically canonical at
the preceding rank. This uses the defining membership rules and the proved
positive-power root law, not a new-rank induction hypothesis. -/
theorem cyclicallyCanonical_of_pow_mem_relators {m : ℕ} (n r : ℕ)
    (hn : 0 < n) (hr : 0 < r) (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) :
    IsCyclicallyCanonical n (r - 1) a := by
  by_cases hr₁ : r = 1
  · subst r
    exact (isCyclicallyCanonical_zero_iff n a).mpr
      (root_properties_of_pow_mem_relators n 1 hn (by omega) a ha).2
  by_cases hr₂ : r = 2
  · subst r
    obtain ⟨b, _, _, hpow, hcan, _⟩ := (mem_relators_two_iff n (a ^ n)).mp ha
    have hab : a = b := pow_left_injective (by omega : n ≠ 0) hpow
    subst b
    exact hcan.of_pow hn
  · exact (((pow_mem_relators_ge_three_iff n r hn (by omega) a).mp ha).2.1).of_pow hn

/-- The nontrivial alternative of the paper's nesting lemma at ranks at least
three. If a primitive cyclic-canonical root has not supplied any relator through
rank r, it cyclically contains a primitive period supplying a rank-r relator.
The induction is on reduced-word length, at the fixed earlier rank r-1. -/
theorem exists_rank_relator_cyclicPowerSubword (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 3 ≤ r)
    (hcore : RankCoreHypotheses m n (r - 1) triangles)
    (x : FreeGroup (Fin m)) (hx : IsPrimitive x)
    (hcan : IsCyclicallyCanonical n (r - 1) x)
    (hnot : x ^ n ∉ (⋃ j ≤ r, relators n j)) :
    ∃ a : FreeGroup (Fin m), IsPrimitive a ∧ FreeGroup.IsCyclicallyReduced a.toWord ∧
      a ^ n ∈ relators n r ∧ IsCyclicPowerSubword a x := by
  have hnpos : 0 < n := by omega
  suffices h : ∀ L : ℕ, ∀ x : FreeGroup (Fin m), x.toWord.length = L →
      IsPrimitive x → IsCyclicallyCanonical n (r - 1) x →
      x ^ n ∉ (⋃ j ≤ r, relators n j) →
      ∃ a : FreeGroup (Fin m), IsPrimitive a ∧ FreeGroup.IsCyclicallyReduced a.toWord ∧
        a ^ n ∈ relators n r ∧ IsCyclicPowerSubword a x by
    exact h x.toWord.length x rfl hx hcan hnot
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro x hlen hx hcan hnot
    by_contra hno
    apply hnot
    refine Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨le_rfl, ?_⟩⟩
    apply (pow_mem_relators_ge_three_iff n r hnpos hr x).mpr
    refine ⟨hx, IsCyclicallyCanonical.pow_of_core m n hm hn hbound (r - 1) hcore x hcan n hnpos, ?_⟩
    intro b hb hbcyc hsub
    by_cases hbearly : b ^ n ∈ (⋃ j ≤ r - 1, relators n j)
    · exact hbearly
    · apply False.elim
      have hbcan := hcan.subperiod hb hsub hbearly
      by_cases hbrel : b ^ n ∈ relators n r
      · exact hno ⟨b, hb, hbcyc, hbrel, hsub⟩
      · have hbnot : b ^ n ∉ (⋃ j ≤ r, relators n j) := by
          intro hfull
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hfull
          obtain ⟨hjr, hbj⟩ := Set.mem_iUnion.mp hj
          rcases lt_or_eq_of_le hjr with hjlt | hjeq
          · exact hbearly (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨by omega, hbj⟩⟩)
          · exact hbrel (by simpa only [hjeq] using hbj)
        have hshort : b.toWord.length < L := by
          rw [← hlen]
          exact length_lt_of_isCyclicPowerSubword hb hsub
        obtain ⟨a, ha, hacyc, harel, hab⟩ :=
          ih b.toWord.length hshort b rfl hb hbcan hbnot
        exact hno ⟨a, ha, hacyc, harel, hab.trans hsub⟩

/-- The exceptional rank-two nesting alternative: the inner primitive period
may supply a rank-one or rank-two relator. The rank-two definition excludes all
nonempty cyclic fifteenth powers, so extracting a primitive root is necessary
before applying the length induction. -/
theorem exists_low_rank_relator_cyclicPowerSubword (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    (hcore : RankCoreHypotheses m n 1 triangles)
    (x : FreeGroup (Fin m)) (hx : IsPrimitive x)
    (hcan : IsCyclicallyCanonical n 1 x)
    (hnot : x ^ n ∉ (⋃ j ≤ 2, relators n j)) :
    ∃ a : FreeGroup (Fin m), IsPrimitive a ∧ FreeGroup.IsCyclicallyReduced a.toWord ∧
      (a ^ n ∈ relators n 1 ∨ a ^ n ∈ relators n 2) ∧ IsCyclicPowerSubword a x := by
  have hnpos : 0 < n := by omega
  suffices h : ∀ L : ℕ, ∀ x : FreeGroup (Fin m), x.toWord.length = L →
      IsPrimitive x → IsCyclicallyCanonical n 1 x →
      x ^ n ∉ (⋃ j ≤ 2, relators n j) →
      ∃ a : FreeGroup (Fin m), IsPrimitive a ∧ FreeGroup.IsCyclicallyReduced a.toWord ∧
        (a ^ n ∈ relators n 1 ∨ a ^ n ∈ relators n 2) ∧ IsCyclicPowerSubword a x by
    exact h x.toWord.length x rfl hx hcan hnot
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro x hlen hx hcan hnot
    have hxpos : 0 < x.toWord.length := List.length_pos_iff.mpr
      (fun h => hx.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
    have hxlong : 1 < x.toWord.length := by
      by_contra hshort
      have hxone : x.toWord.length = 1 := by omega
      exact hnot (Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨by omega,
        (mem_relators_one_iff n (x ^ n)).mpr ⟨x, hxone, rfl⟩⟩⟩)
    by_contra hno
    apply hnot
    refine Set.mem_iUnion.mpr ⟨2, Set.mem_iUnion.mpr ⟨le_rfl, ?_⟩⟩
    apply (mem_relators_two_iff n (x ^ n)).mpr
    refine ⟨x, hx, hxlong, rfl,
      IsCyclicallyCanonical.pow_of_core m n hm hn hbound 1 hcore x hcan n hnpos, ?_⟩
    intro d hdcyc hd hdx
    obtain ⟨b, hb, hbcyc, hbx⟩ := exists_primitive_cyclicPowerSubword hd hdcyc hdx
    have hbnot : b ^ n ∉ (⋃ j ≤ 2, relators n j) := by
      intro hfull
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hfull
      obtain ⟨hjbound, hbj⟩ := Set.mem_iUnion.mp hj
      have hjcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hjcases with hj0 | hj1 | hj2
      · subst j
        rw [relators_zero, Set.mem_singleton_iff] at hbj
        rcases pow_eq_one_iff.mp hbj with hb1 | hn0
        · exact hb.ne_one hb1
        · omega
      · exact hno ⟨b, hb, hbcyc, Or.inl (by simpa only [hj1] using hbj), hbx⟩
      · exact hno ⟨b, hb, hbcyc, Or.inr (by simpa only [hj2] using hbj), hbx⟩
    have hbnot₁ : b ^ n ∉ (⋃ j ≤ 1, relators n j) := by
      intro hearly
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hearly
      obtain ⟨hjbound, hbj⟩ := Set.mem_iUnion.mp hj
      exact hbnot (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨by omega, hbj⟩⟩)
    have hbcan := hcan.subperiod hb hbx hbnot₁
    have hshort : b.toWord.length < L := by
      rw [← hlen]
      exact length_lt_of_isCyclicPowerSubword hb hbx
    obtain ⟨a, ha, hacyc, harel, hab⟩ :=
      ih b.toWord.length hshort b rfl hb hbcan hbnot
    exact hno ⟨a, ha, hacyc, harel, hab.trans hbx⟩

end BurnsideX.Proof
