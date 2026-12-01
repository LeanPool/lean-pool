/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Balanced representatives of cyclic coproduct normal forms

The decoding expressions below use existing list products, free-group powers,
and `ZMod.valMinAbs`. They introduce no new mathematical definitions and assume
no correspondence with the paper's canonical words.
-/

@[expose] public section

namespace ART.RankOneNormalForms

/-- The generator map sends the explicit product of balanced generator powers
to the product of the given existing coproduct normal form. -/
theorem map_balanced_prod {ι : Type*} (n : ℕ)
    (φ : FreeGroup ι →* Monoid.CoprodI (fun _ : ι => Multiplicative (ZMod n)))
    (hφ : ∀ i : ι, φ (FreeGroup.of i) =
      Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1))
    (w : Monoid.CoprodI.Word (fun _ : ι => Multiplicative (ZMod n))) :
    φ ((w.toList.map (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod) = w.prod := by
  rw [map_list_prod, List.map_map, Monoid.CoprodI.Word.prod]
  congr 1
  apply List.map_congr_left
  intro l _
  change φ (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs) =
    Monoid.CoprodI.of (M := fun _ : ι => Multiplicative (ZMod n)) (i := l.1) l.2
  rw [map_zpow, hφ, ← map_zpow]
  congr 1
  apply Multiplicative.ext
  simp only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one, ZMod.coe_valMinAbs]

/-- A syllable of an existing coproduct normal form has a nonzero balanced
exponent, since its value is not the identity of the cyclic factor. -/
theorem balanced_exponent_ne_zero {ι : Type*} (n : ℕ)
    (w : Monoid.CoprodI.Word (fun _ : ι => Multiplicative (ZMod n)))
    (l : Σ _ : ι, Multiplicative (ZMod n)) (hl : l ∈ w.toList) :
    l.2.toAdd.valMinAbs ≠ 0 := by
  intro hz
  apply w.ne_one l hl
  apply Multiplicative.ext
  exact (ZMod.valMinAbs_eq_zero l.2.toAdd).mp hz

/-- Every letter in a generator's integer power has that generator as index. -/
theorem fst_eq_of_mem_generator_zpow {ι : Type*} [DecidableEq ι] (i : ι) (k : ℤ)
    (x : ι × Bool) (hx : x ∈ (FreeGroup.of i ^ k).toWord) : x.1 = i := by
  rw [FreeGroup.toWord_of_zpow] at hx
  exact congrArg Prod.fst (List.eq_of_mem_replicate hx)

/-- A nonzero generator power has a nonempty reduced word. -/
theorem generator_zpow_toWord_ne_nil {ι : Type*} [DecidableEq ι]
    (i : ι) (k : ℤ) (hk : k ≠ 0) : (FreeGroup.of i ^ k).toWord ≠ [] := by
  intro hnil
  have hlen := congrArg List.length hnil
  rw [FreeGroup.toWord_of_zpow, List.length_replicate, List.length_nil] at hlen
  exact hk (Int.natAbs_eq_zero.mp hlen)

/-- Expanding an existing coproduct normal form into balanced generator powers
is literally freely reduced: each syllable is reduced, and distinct adjacent
factor indices prevent cancellation at the joins. -/
theorem isReduced_balanced_expansion {ι : Type*} [DecidableEq ι] (n : ℕ)
    (w : Monoid.CoprodI.Word (fun _ : ι => Multiplicative (ZMod n))) :
    FreeGroup.IsReduced ((w.toList.map
      (fun l => (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord)).flatten) := by
  have hnonempty : [] ∉ w.toList.map
      (fun l => (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord) := by
    intro hempty
    obtain ⟨l, hl, hnil⟩ := List.mem_map.mp hempty
    exact generator_zpow_toWord_ne_nil l.1 l.2.toAdd.valMinAbs
      (balanced_exponent_ne_zero n w l hl) hnil
  change List.IsChain _ _
  apply (List.isChain_flatten hnonempty).mpr
  constructor
  · intro L hL
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hL
    exact FreeGroup.isReduced_toWord
  · rw [List.isChain_map]
    apply w.chain_ne.imp
    intro l l' hne x hx y hy hsame
    have hxi := fst_eq_of_mem_generator_zpow l.1 l.2.toAdd.valMinAbs x
      (List.mem_of_mem_getLast? hx)
    have hyi := fst_eq_of_mem_generator_zpow l'.1 l'.2.toAdd.valMinAbs y
      (List.mem_of_mem_head? hy)
    exact False.elim (hne (hxi.symm.trans (hsame.trans hyi)))

/-- Multiplying free-group elements is represented by concatenating their
existing reduced words, before any subsequent reduction. -/
theorem mk_flatten_toWord_map {ι : Type*} [DecidableEq ι] (L : List (FreeGroup ι)) :
    FreeGroup.mk (L.map FreeGroup.toWord).flatten = L.prod := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons, List.flatten_cons, ← FreeGroup.mul_mk, FreeGroup.mk_toWord,
      ih, List.prod_cons]

/-- The explicit balanced expansion is exactly the reduced word of its decoded
free-group element; no cancellation is hidden by the product expression. -/
theorem toWord_balanced_prod {ι : Type*} [DecidableEq ι] (n : ℕ)
    (w : Monoid.CoprodI.Word (fun _ : ι => Multiplicative (ZMod n))) :
    ((w.toList.map (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod).toWord =
      (w.toList.map (fun l => (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord)).flatten := by
  rw [← mk_flatten_toWord_map, List.map_map, FreeGroup.toWord_mk]
  exact FreeGroup.isReduced_iff_reduce_eq.mp (isReduced_balanced_expansion n w)

/-- The raw signed-letter expansion of a generator's integer power. -/
theorem toWord_generator_zpow {ι : Type*} [DecidableEq ι] (i : ι) (k : ℤ) :
    (FreeGroup.of i ^ k).toWord =
      if 0 ≤ k then List.replicate k.natAbs (i, true)
      else List.replicate k.natAbs (i, false) := by
  by_cases hk : 0 ≤ k
  · simp only [ite_eq_left hk]
    simp [hk]
  · simp only [ite_eq_right hk]
    simp [hk]

/-- Each decoded syllable is bounded by half the positive modulus. -/
theorem balanced_syllable_length_le {ι : Type*} [DecidableEq ι] (n : ℕ) [NeZero n]
    (l : Σ _ : ι, Multiplicative (ZMod n)) :
    (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord.length ≤ n / 2 := by
  rw [FreeGroup.toWord_of_zpow, List.length_replicate]
  exact ZMod.natAbs_valMinAbs_le l.2.toAdd

/-- A nonempty signed-letter prefix of the balanced expansion records exactly
the first factor index of the coproduct normal form. -/
theorem fstIdx_eq_of_prefix_balanced_expansion {ι : Type*} [DecidableEq ι] (n : ℕ)
    (w : Monoid.CoprodI.Word (fun _ : ι => Multiplicative (ZMod n)))
    (x : ι × Bool)
    (hx : [x] <+: (w.toList.map
      (fun l => (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord)).flatten) :
    w.fstIdx = some x.1 := by
  induction w using Monoid.CoprodI.Word.consRecOn with
  | empty =>
    have hlen := hx.length_le
    simp only [Monoid.CoprodI.Word.empty_toList, List.map_nil, List.flatten_nil,
      List.length_singleton, List.length_nil] at hlen
    omega
  | cons i a w _ hne _ =>
    have ha0 : a.toAdd.valMinAbs ≠ 0 := by
      intro hz
      apply hne
      apply Multiplicative.ext
      exact (ZMod.valMinAbs_eq_zero a.toAdd).mp hz
    have hblock := generator_zpow_toWord_ne_nil i a.toAdd.valMinAbs ha0
    change [x] <+: (FreeGroup.of i ^ a.toAdd.valMinAbs).toWord ++
      (w.toList.map (fun l => (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord)).flatten at hx
    have hhead := hx.head (by simp)
    simp only [List.head_cons, List.head_append_of_ne_nil hblock] at hhead
    have hi := fst_eq_of_mem_generator_zpow i a.toAdd.valMinAbs _ (List.head_mem hblock)
    rw [← hhead] at hi
    rw [Monoid.CoprodI.Word.fstIdx_cons]
    exact congrArg some hi.symm

/-- A constant signed run cannot cross the join between distinct coproduct
factor indices. Thus every run in the explicit balanced expansion has length
at most half the modulus. -/
theorem signed_run_length_le_balanced_expansion {ι : Type*} [DecidableEq ι]
    (n : ℕ) [NeZero n]
    (w : Monoid.CoprodI.Word (fun _ : ι => Multiplicative (ZMod n)))
    (i : ι) (b : Bool) (k : ℕ)
    (hsub : List.replicate k (i, b) <:+: (w.toList.map
      (fun l => (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord)).flatten) :
    k ≤ n / 2 := by
  induction w using Monoid.CoprodI.Word.consRecOn with
  | empty =>
    have hlen := hsub.length_le
    simp only [Monoid.CoprodI.Word.empty_toList, List.map_nil, List.flatten_nil,
      List.length_replicate, List.length_nil] at hlen
    omega
  | cons j a w hfirst _ ih =>
    change List.replicate k (i, b) <:+: (FreeGroup.of j ^ a.toAdd.valMinAbs).toWord ++
      (w.toList.map (fun l => (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord)).flatten at hsub
    rcases List.infix_append_iff_ne_nil.mp hsub with hleft | hright | hcross
    · have hlen := hleft.length_le
      rw [List.length_replicate] at hlen
      exact hlen.trans (balanced_syllable_length_le n ⟨j, a⟩)
    · exact ih hright
    · obtain ⟨L, R, hL, hR, heq, hLsuff, hRpref⟩ := hcross
      obtain ⟨_, hLrep, hRrep⟩ := List.replicate_eq_append_iff.mp heq
      have hLhead : L.head hL = (i, b) := (List.eq_replicate_iff.mp hLrep).2 _ (List.head_mem hL)
      have hRhead : R.head hR = (i, b) := (List.eq_replicate_iff.mp hRrep).2 _ (List.head_mem hR)
      have hletter := hLsuff.subset (List.head_mem hL)
      rw [hLhead] at hletter
      have hij := fst_eq_of_mem_generator_zpow j a.toAdd.valMinAbs (i, b) hletter
      have hsingle : [R.head hR] <+: R :=
        List.singleton_prefix_iff_head?_eq_some.mpr (List.head?_eq_some_head hR)
      rw [hRhead] at hsingle
      have hwfirst := fstIdx_eq_of_prefix_balanced_expansion n w (i, b) (hsingle.trans hRpref)
      rw [hij] at hwfirst
      exact False.elim (hfirst hwfirst)

/-- The freely reduced balanced decoding satisfies the literal bounded-run
criterion needed for rank-one canonical words. -/
theorem signed_run_length_le_balanced_prod {ι : Type*} [DecidableEq ι]
    (n : ℕ) [NeZero n]
    (w : Monoid.CoprodI.Word (fun _ : ι => Multiplicative (ZMod n)))
    (i : ι) (b : Bool) (k : ℕ)
    (hsub : List.replicate k (i, b) <:+:
      ((w.toList.map (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod).toWord) :
    k ≤ n / 2 := by
  rw [toWord_balanced_prod] at hsub
  exact signed_run_length_le_balanced_expansion n w i b k hsub

end ART.RankOneNormalForms
