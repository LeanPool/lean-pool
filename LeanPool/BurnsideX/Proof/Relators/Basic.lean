/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.StageConstruction

/-!
# Relators: Basic

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

@[reducible] noncomputable instance instStageInput (n s : ℕ) : StageRaw.Input n
    s := StageRaw.input n s

/-- Definition obligation: canonical words of rank `r`, encoded by their reduced
free-group elements. -/
@[reducible] noncomputable def canonicalWords {m : ℕ} (n r : ℕ) : Set (FreeGroup (Fin m)) :=
  (StageRaw.stage n r).canonical m

/-- Basic obligation: rank zero consists of all reduced representatives, hence
all elements in the free-group encoding. -/
theorem canonicalWords_zero (m n : ℕ) : canonicalWords (m := m) n 0 = Set.univ := by
  rfl

/-- Definition obligation: the relators of a given rank. -/
@[reducible] noncomputable def relators {m : ℕ} (n r : ℕ) : Set (FreeGroup (Fin m)) :=
  (StageRaw.stage n r).relators m

/-- Basic obligation: the initial relator set is the singleton empty word. -/
theorem relators_zero (m n : ℕ) : relators (m := m) n 0 = {1} := by
  rfl

/-- The rank-zero kernel is trivial, derived from the initial relator rule. -/
theorem rankZero_normalClosure (m n : ℕ) :
    Subgroup.normalClosure (⋃ i ≤ 0, relators (m := m) n i) = ⊥ := by
  have hset : (⋃ i ≤ 0, relators (m := m) n i) = {1} := by
    ext x
    simp [relators_zero]
  rw [hset]
  exact Subgroup.normalClosure_eq_bot_iff.mpr Set.Subset.rfl

/-- Definition obligation: cyclically canonical words, as in `canc_def`. -/
noncomputable def IsCyclicallyCanonical {m : ℕ} (n r : ℕ) : FreeGroup (Fin m) → Prop :=
  fun a => if r = 0 then FreeGroup.IsCyclicallyReduced a.toWord else
    StageRaw.cyclic n ((StageRaw.stage n r).canonical m) ((StageRaw.stage n r).history m) a

/-- Basic obligation: rank zero uses mathlib's cyclic reduction convention,
which includes the identity. -/
theorem isCyclicallyCanonical_zero_iff {m : ℕ} (n : ℕ) (a : FreeGroup (Fin m)) :
    IsCyclicallyCanonical n 0 a ↔ FreeGroup.IsCyclicallyReduced a.toWord := by
  rfl

/-- The positive-rank definition, with the positive
primitive-root exponent and the explicit no-earlier-relator condition. -/
theorem isCyclicallyCanonical_pos_iff {m : ℕ} (n i : ℕ) (hi : 0 < i)
    (a : FreeGroup (Fin m)) :
    IsCyclicallyCanonical n i a ↔ FreeGroup.IsCyclicallyReduced a.toWord ∧
      (∃ A ∈ canonicalWords n i,
        (List.replicate 15 a.toWord).flatten <:+: A.toWord) ∧
      ∃ b : FreeGroup (Fin m), ∃ k : ℕ, IsPrimitive b ∧ 0 < k ∧ a = b ^ k ∧
        b ^ n ∉ (⋃ j ≤ i, relators n j) := by
  simp only [IsCyclicallyCanonical, ite_eq_right (Nat.ne_of_gt hi), StageRaw.cyclic,
    canonicalWords, relators, ← StageRaw.history_eq]

/-- Definition obligation: the fifteenth power of `b` occurs in a cyclic shift
of the reduced word of `a`, with the relevant power interpreted without cancellation. -/
noncomputable def IsCyclicPowerSubword {m : ℕ} :
    FreeGroup (Fin m) → FreeGroup (Fin m) → Prop :=
  StageRaw.cyclicSub

/-- Basic obligation: the literal cyclic-occurrence characterization. A shift
is a list rotation, so the power lies in one finite cyclic word without cancellation. -/
theorem isCyclicPowerSubword_iff {m : ℕ} (b a : FreeGroup (Fin m)) :
    IsCyclicPowerSubword b a ↔ ∃ i : ℕ,
      (List.replicate 15 b.toWord).flatten <:+: a.toWord.rotate i := by
  rfl

/-- Basic obligation: rank-one relators are n-th powers of single letters. -/
theorem mem_relators_one_iff {m : ℕ} (n : ℕ) (x : FreeGroup (Fin m)) :
    x ∈ relators n 1 ↔ ∃ a : FreeGroup (Fin m), a.toWord.length = 1 ∧ x = a ^ n := by
  rfl

/-- The rank-two definition, with the cyclic
centralizer interpretation expressed through the proved primitive equivalence. -/
theorem mem_relators_two_iff {m : ℕ} (n : ℕ) (x : FreeGroup (Fin m)) :
    x ∈ relators n 2 ↔ ∃ a : FreeGroup (Fin m), IsPrimitive a ∧ 1 < a.toWord.length ∧
      x = a ^ n ∧ IsCyclicallyCanonical n 1 x ∧
      ∀ b : FreeGroup (Fin m), FreeGroup.IsCyclicallyReduced b.toWord → b ≠ 1 →
        ¬IsCyclicPowerSubword b a := by
  rfl

/-- Basic obligation: higher relator ranks are determined by earlier ranks of
the primitive periods occurring cyclically in their roots. For positive n,
including rank zero in the earlier union adds no primitive n-th power. -/
theorem mem_relators_ge_three_iff {m : ℕ} (n r : ℕ) (hn : 0 < n) (hr : 3 ≤ r)
    (x : FreeGroup (Fin m)) :
    x ∈ relators n r ↔ ∃ a : FreeGroup (Fin m), IsPrimitive a ∧ x = a ^ n ∧
      IsCyclicallyCanonical n (r - 1) x ∧
      ∀ b : FreeGroup (Fin m), IsPrimitive b → FreeGroup.IsCyclicallyReduced b.toWord →
        IsCyclicPowerSubword b a → b ^ n ∈ (⋃ i ≤ r - 1, relators n i) := by
  have _ := hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  change x ∈ StageRaw.nextRelators n (k + 3) (StageRaw.stage n (k + 2)) m ↔ _
  simp only [StageRaw.nextRelators, ite_eq_right (by omega : k + 3 ≠ 2), show k + 3 - 1 = k +
      2 by omega,
    IsCyclicallyCanonical, ite_eq_right (by omega : k + 2 ≠ 0), Set.mem_ofPred_eq,
        IsCyclicPowerSubword, relators, ← StageRaw.history_eq]

/-- Cyclic canonicality always includes literal cyclic reduction. -/
theorem IsCyclicallyCanonical.cyclicallyReduced {m n r : ℕ} {a : FreeGroup (Fin m)}
    (ha : IsCyclicallyCanonical n r a) : FreeGroup.IsCyclicallyReduced a.toWord := by
  by_cases hr : r = 0
  · subst r
    exact (isCyclicallyCanonical_zero_iff n a).mp ha
  · exact ((isCyclicallyCanonical_pos_iff n r (by omega) a).mp ha).1

/-- Positive-rank cyclic canonical words are nonidentity, by the positive
primitive-root exponent in their corrected definition. -/
theorem IsCyclicallyCanonical.ne_one {m n r : ℕ} {a : FreeGroup (Fin m)}
    (ha : IsCyclicallyCanonical n r a) (hr : 0 < r) : a ≠ 1 := by
  obtain ⟨_, _, b, k, hb, hk, hpow, _⟩ := (isCyclicallyCanonical_pos_iff n r hr a).mp ha
  intro haone
  rw [haone] at hpow
  rcases pow_eq_one_iff.mp hpow.symm with hb1 | hk0
  · exact hb.ne_one hb1
  · omega

/-- For a primitive period, cyclic canonicality of its n-th power excludes
that same n-th power from all relator ranks through the indicated rank. Positive
primitive-root uniqueness identifies the root in the characterization. -/
theorem IsCyclicallyCanonical.pow_not_mem_earlier {m n r : ℕ}
    {a : FreeGroup (Fin m)} (hcan : IsCyclicallyCanonical n r (a ^ n))
    (ha : IsPrimitive a) (hr : 0 < r) (hn : 0 < n) :
    a ^ n ∉ (⋃ i ≤ r, relators n i) := by
  obtain ⟨_, _, b, k, hb, hk, hpow, hnot⟩ :=
    (isCyclicallyCanonical_pos_iff n r hr (a ^ n)).mp hcan
  have hab : a = b := ha.eq_of_pow_eq_pow hb hn hk hpow
  rw [hab]
  exact hnot

/-- Positive-rank relators are absent from every earlier rank. This follows
from the defining cyclic-canonical membership, without a rank-realization law. -/
theorem relator_not_mem_earlier_of_definition {m : ℕ} (n r : ℕ) (hn : 0 < n) (hr : 0 < r)
    (x : FreeGroup (Fin m)) (hx : x ∈ relators n r) :
    x ∉ (⋃ i ≤ r - 1, relators n i) := by
  by_cases hr₁ : r = 1
  · subst r
    obtain ⟨a, hlen, hpow⟩ := (mem_relators_one_iff n x).mp hx
    intro hearly
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hearly
    obtain ⟨hir, hxi⟩ := Set.mem_iUnion.mp hi
    have hi0 : i = 0 := by omega
    subst i
    rw [relators_zero, Set.mem_singleton_iff] at hxi
    have hpowone : a ^ n = 1 := hpow.symm.trans hxi
    rcases pow_eq_one_iff.mp hpowone with ha1 | hn0
    · exact (isPrimitive_of_length_eq_one a hlen).ne_one ha1
    · omega
  by_cases hr₂ : r = 2
  · subst r
    obtain ⟨a, ha, _, hpow, hcan, _⟩ := (mem_relators_two_iff n x).mp hx
    rw [hpow] at hcan
    rw [hpow]
    exact hcan.pow_not_mem_earlier ha (by omega) hn
  · obtain ⟨a, ha, hpow, hcan, _⟩ := (mem_relators_ge_three_iff n r hn (by omega) x).mp hx
    rw [hpow] at hcan
    rw [hpow]
    exact hcan.pow_not_mem_earlier ha (by omega) hn

/-- Relator ranks are disjoint by their membership definitions. -/
theorem relators_disjoint_of_lt {m : ℕ} (n : ℕ) (hn : 0 < n) (i r : ℕ) (hir : i < r) :
    Disjoint (relators (m := m) n i) (relators n r) := by
  apply Set.disjoint_left.mpr
  intro x hxi hxr
  exact relator_not_mem_earlier_of_definition n r hn (by omega) x hxr
    (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨by omega, hxi⟩⟩)

/-- The higher-rank membership rule expressed directly for a specified root;
unique n-th roots eliminate the existential root in the defining rule. -/
theorem pow_mem_relators_ge_three_iff {m : ℕ} (n r : ℕ) (hn : 0 < n) (hr : 3 ≤ r)
    (a : FreeGroup (Fin m)) :
    a ^ n ∈ relators n r ↔ IsPrimitive a ∧ IsCyclicallyCanonical n (r - 1) (a ^ n) ∧
      ∀ b : FreeGroup (Fin m), IsPrimitive b → FreeGroup.IsCyclicallyReduced b.toWord →
        IsCyclicPowerSubword b a → b ^ n ∈ (⋃ i ≤ r - 1, relators n i) := by
  constructor
  · intro hrel
    obtain ⟨b, hb, hpow, hcan, hperiods⟩ := (mem_relators_ge_three_iff n r hn hr (a ^ n)).mp hrel
    have hab : a = b := pow_left_injective (by omega : n ≠ 0) hpow
    subst b
    exact ⟨hb, hcan, hperiods⟩
  · rintro ⟨ha, hcan, hperiods⟩
    exact (mem_relators_ge_three_iff n r hn hr (a ^ n)).mpr ⟨a, ha, rfl, hcan, hperiods⟩

/-- Every positive-rank relator has a primitive cyclically reduced root. This
is derived from the rank-specific definition interfaces, independently of the
simultaneous rank-realization theorem. -/
theorem relator_exists_primitive_root {m : ℕ} (n r : ℕ) (hn : 0 < n) (hr : 0 < r)
    (x : FreeGroup (Fin m)) (hx : x ∈ relators n r) :
    ∃ a : FreeGroup (Fin m), IsPrimitive a ∧ FreeGroup.IsCyclicallyReduced a.toWord ∧ x = a ^
        n := by
  by_cases hr₁ : r = 1
  · subst r
    obtain ⟨a, hlen, hpow⟩ := (mem_relators_one_iff n x).mp hx
    have hcyc : FreeGroup.IsCyclicallyReduced a.toWord := by
      obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hlen
      rw [hc]
      exact FreeGroup.IsCyclicallyReduced.singleton
    exact ⟨a, isPrimitive_of_length_eq_one a hlen, hcyc, hpow⟩
  by_cases hr₂ : r = 2
  · subst r
    obtain ⟨a, ha, _, hpow, hcan, _⟩ := (mem_relators_two_iff n x).mp hx
    have hcyc := hcan.cyclicallyReduced
    rw [hpow] at hcyc
    exact ⟨a, ha, cyclicallyReduced_of_pow a n (by omega) hcyc, hpow⟩
  · obtain ⟨a, ha, hpow, hcan, _⟩ := (mem_relators_ge_three_iff n r hn (by omega) x).mp hx
    have hcyc := hcan.cyclicallyReduced
    rw [hpow] at hcyc
    exact ⟨a, ha, cyclicallyReduced_of_pow a n (by omega) hcyc, hpow⟩

/-- Any specified n-th root of a positive-rank relator is primitive and
cyclically reduced, by uniqueness of n-th roots in the free group. -/
theorem root_properties_of_pow_mem_relators {m : ℕ} (n r : ℕ) (hn : 0 < n) (hr : 0 < r)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) :
    IsPrimitive a ∧ FreeGroup.IsCyclicallyReduced a.toWord := by
  obtain ⟨b, hb, hcyc, hpow⟩ := relator_exists_primitive_root n r hn hr (a ^ n) ha
  have hab : a = b := pow_left_injective (by omega : n ≠ 0) hpow
  subst b
  exact ⟨hb, hcyc⟩

/-- Two roots at the same positive relator rank cannot cyclically nest fifteen
whole periods. The exceptional first two ranks use their defining length and
power exclusions; higher ranks would put the inner relator at an earlier rank. -/
theorem not_cyclicPowerSubword_of_same_relator_rank {m : ℕ} (n r : ℕ)
    (hn : 0 < n) (hr : 0 < r) (x y : FreeGroup (Fin m))
    (hx : x ^ n ∈ relators n r) (hy : y ^ n ∈ relators n r) :
    ¬IsCyclicPowerSubword x y := by
  obtain ⟨hxprim, hxcyc⟩ := root_properties_of_pow_mem_relators n r hn hr x hx
  by_cases hr₁ : r = 1
  · subst r
    obtain ⟨a, halen, hapow⟩ := (mem_relators_one_iff n (x ^ n)).mp hx
    obtain ⟨b, hblen, hbpow⟩ := (mem_relators_one_iff n (y ^ n)).mp hy
    have hxa : x = a := pow_left_injective (by omega : n ≠ 0) hapow
    have hyb : y = b := pow_left_injective (by omega : n ≠ 0) hbpow
    intro hsub
    obtain ⟨i, hi⟩ := (isCyclicPowerSubword_iff x y).mp hsub
    have hlen := hi.length_le
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, List.length_rotate, hxa, hyb, halen, hblen] at hlen
    omega
  by_cases hr₂ : r = 2
  · subst r
    obtain ⟨a, _, _, hpow, _, hperiods⟩ := (mem_relators_two_iff n (y ^ n)).mp hy
    have hya : y = a := pow_left_injective (by omega : n ≠ 0) hpow
    rw [hya]
    exact hperiods x hxcyc hxprim.ne_one
  · intro hsub
    have hperiods := ((pow_mem_relators_ge_three_iff n r hn (by omega) y).mp hy).2.2
    exact relator_not_mem_earlier_of_definition n r hn hr (x ^ n) hx
      (hperiods x hxprim hxcyc hsub)

/-- IH 5's same-rank bound, now proved from the relator definitions and the
previously checked Fine--Wilf/non-nesting word argument. -/
theorem relators_same_rank_smallCancellation {m : ℕ} (n r : ℕ)
    (hn : 15 ≤ n) (hr : 0 < r) (x y : FreeGroup (Fin m))
    (hx : x ^ n ∈ relators n r) (hy : y ^ n ∈ relators n r)
    (hxy : x ≠ y) (hlenxy : x.toWord.length ≤ y.toWord.length)
    (c : List (Fin m × Bool)) (hcx : c <+: (x ^ n).toWord) (hcy : c <+: (y ^ n).toWord) :
    c.length < min (16 * x.toWord.length) (2 * y.toWord.length) := by
  obtain ⟨hxprim, hxcyc⟩ := root_properties_of_pow_mem_relators n r (by omega) hr x hx
  obtain ⟨hyprim, hycyc⟩ := root_properties_of_pow_mem_relators n r (by omega) hr y hy
  apply smallCancellation_of_no_nesting x y hxprim hyprim hxcyc hycyc hxy hlenxy ?_ n hn c hcx hcy
  intro hsub
  exact not_cyclicPowerSubword_of_same_relator_rank n r (by omega) hr x y hx hy
    ((isCyclicPowerSubword_iff x y).mpr ⟨0, by simpa only [List.rotate_zero] using hsub⟩)

end BurnsideX.Proof
