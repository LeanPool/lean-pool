/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Axioms.Diamond

/-!
# Guessing ladders from diamond

A ladder is an increasing countable sequence cofinal below a nonzero countable
limit ordinal. Diamond supplies a ladder system which guesses every uncountable
subset by a whole ladder, the combinatorial principle used in Nyikos's example.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Order
open scoped Cardinal Ordinal

namespace TopologyByExample.OrdinalCombinatorics

/-- The first uncountable ordinal has a least element. -/
local instance : OrderBot OmegaOne := WellFoundedLT.toOrderBot OmegaOne

/-- The nonzero countable limit stages. -/
abbrev LimitStage := {a : OmegaOne // IsSuccLimit a}

/-- A strictly increasing countable cofinal sequence below a stage. -/
structure Ladder (a : OmegaOne) where
  /-- The successive points of the ladder. -/
  point : ℕ → OmegaOne
  /-- Ladder points precede the stage. -/
  below : ∀ n, point n < a
  /-- Points occur in strictly increasing order. -/
  strictMono : StrictMono point
  /-- Every earlier ordinal is below some ladder point. -/
  cofinal : ∀ b < a, ∃ n, b < point n

/-- A cofinal subset below a countable limit stage contains a ladder. -/
theorem exists_ladder_in (a : LimitStage) {A : Set OmegaOne}
    (hA : A ⊆ Iio a.val) (hcof : ∀ b < a.val, ∃ c ∈ A, b < c) :
    ∃ L : Ladder a.val, range L.point ⊆ A := by
  classical
  obtain ⟨e, he⟩ := (to_countable (Iio a.val)).exists_surjective
    ⟨⊥, a.property.bot_lt⟩
  have hex (b : Iio a.val) : ∃ c : Iio a.val, c.val ∈ A ∧ b < c := by
    obtain ⟨c, hc, hbc⟩ := hcof b b.property
    exact ⟨⟨c, hA hc⟩, hc, hbc⟩
  choose f hf using hex
  let g : ℕ → Iio a.val := Nat.rec (f (e 0)) (fun n p ↦ f (max p (e (n + 1))))
  have hgA (n : ℕ) : (g n).val ∈ A := by
    cases n with
    | zero => exact (hf _).1
    | succ n => exact (hf _).1
  have hge (n : ℕ) : e n < g n := by
    cases n with
    | zero => exact (hf _).2
    | succ n => exact (le_max_right _ _).trans_lt (hf _).2
  have hgm : StrictMono g := strictMono_nat_of_lt_succ fun n ↦
    (le_max_left _ _).trans_lt (hf _).2
  refine ⟨⟨fun n ↦ (g n).val, fun n ↦ (g n).property,
    fun _ _ h ↦ hgm h, ?_⟩, ?_⟩
  · intro b hb
    obtain ⟨n, hn⟩ := he ⟨b, hb⟩
    refine ⟨n, ?_⟩
    have h := hge n
    rw [hn] at h
    exact h
  · rintro _ ⟨n, rfl⟩
    exact hgA n

/-- Every countable limit stage has a ladder. -/
theorem exists_ladder (a : LimitStage) : Nonempty (Ladder a.val) := by
  obtain ⟨L, _⟩ := exists_ladder_in a (A := Iio a.val) Subset.rfl (fun b hb ↦ by
    obtain ⟨c, hbc, hca⟩ := a.property.lt_iff_nonempty_Ioo.1 hb
    exact ⟨c, hca, hbc⟩)
  exact ⟨L⟩

/-- An uncountable subset of the first uncountable ordinal is cofinal. -/
theorem isCofinal_of_uncountable {S : Set OmegaOne} (hS : ¬S.Countable) : IsCofinal S := by
  by_contra h
  obtain ⟨a, ha⟩ := not_isCofinal_iff.1 h
  exact hS ((to_countable (Iio a)).mono (fun x hx ↦ ha x hx))

/-- A ladder system which guesses every uncountable subset by an entire ladder. -/
structure GuessingLadderSystem where
  /-- The ladder at each countable limit stage. -/
  ladder : ∀ a : LimitStage, Ladder a.val
  /-- Some ladder is contained in each uncountable subset. -/
  guesses : ∀ S : Set OmegaOne, ¬S.Countable → ∃ a, range (ladder a).point ⊆ S

/-- Nonzero limit stages form a club in the first uncountable ordinal. -/
theorem isClub_limitStages : IsClub {a : OmegaOne | IsSuccLimit a} := by
  let := SuccOrder.ofLinearWellFoundedLT OmegaOne
  have hcf : Order.cof OmegaOne ≠ ℵ₀ := by
    simpa only [RudinDowker.cof_index, Nat.cast_zero, zero_add] using
      Cardinal.aleph0_lt_aleph_one.ne'
  have hc : IsClub {a : OmegaOne | ∀ b < a, Order.succ b < a} :=
    IsClub.diag hcf (fun b ↦ isClub_Ioi (Order.succ b))
  have he : {a : OmegaOne | IsSuccLimit a} =
      {a : OmegaOne | ∀ b < a, Order.succ b < a} ∩ Ioi ⊥ := by
    ext a
    simp only [mem_ofPred_eq, mem_inter_iff, mem_Ioi,
      ← isSuccPrelimit_iff_succ_lt, isSuccLimit_iff_of_orderBot, ne_eq, ← bot_lt_iff_ne_bot]
    exact and_comm
  rw [he]
  exact hc.inter hcf (isClub_Ioi _)

/-- A bounded set is guessed completely at a later limit stage. -/
theorem DiamondSequence.guess_bounded_limit (d : DiamondSequence) {A : Set OmegaOne}
    {b : OmegaOne} (hA : A ⊆ Iio b) : ∃ a : LimitStage, b < a.val ∧ d.guess a = A := by
  have hcf : Order.cof OmegaOne ≠ ℵ₀ := by
    simpa only [RudinDowker.cof_index, Nat.cast_zero, zero_add] using
      Cardinal.aleph0_lt_aleph_one.ne'
  obtain ⟨a, ha, halim, hba⟩ := d.stationary A
    (isClub_limitStages.inter hcf (isClub_Ioi b))
  change b < a at hba
  refine ⟨⟨a, halim⟩, hba, ha.trans (inter_eq_left.2 ?_)⟩
  intro x hx
  change x < a
  exact (show x < b from hA hx).trans hba

/-- Diamond implies the uncountable-set guessing ladder principle. -/
theorem Diamond.guessing_ladders (h : Diamond) : Nonempty GuessingLadderSystem := by
  classical
  obtain ⟨d⟩ := h
  let good (a : LimitStage) := ∀ b < a.val, ∃ c ∈ d.guess a, b < c
  have hex (a : LimitStage) : ∃ L : Ladder a.val,
      good a → range L.point ⊆ d.guess a := by
    by_cases ha : good a
    · obtain ⟨L, hL⟩ := exists_ladder_in a (d.below a) ha
      exact ⟨L, fun _ ↦ hL⟩
    · exact ⟨Classical.choice (exists_ladder a), fun h ↦ (ha h).elim⟩
  choose L hL using hex
  refine ⟨⟨L, ?_⟩⟩
  intro S hS
  have hcof := isCofinal_of_uncountable hS
  have hex (b : OmegaOne) : ∃ c ∈ S, b < c := by
    obtain ⟨b', hb'⟩ := exists_gt b
    obtain ⟨c, hc, hbc⟩ := hcof b'
    exact ⟨c, hc, hb'.trans_le hbc⟩
  choose f hf using hex
  have hcf : Order.cof OmegaOne ≠ ℵ₀ := by
    simpa only [RudinDowker.cof_index, Nat.cast_zero, zero_add] using
      Cardinal.aleph0_lt_aleph_one.ne'
  have hC : IsClub {a : OmegaOne | ∀ b < a, f b < a} :=
    IsClub.diag hcf (fun b ↦ isClub_Ioi (f b))
  obtain ⟨a, ha, hCa, hpos⟩ := d.stationary S
    (hC.inter hcf (isClub_Ioi (⊥ : OmegaOne)))
  have halim : IsSuccLimit a := by
    apply isSuccLimit_iff_of_orderBot.2
    refine ⟨ne_of_gt hpos, isSuccPrelimit_iff_forall_lt_nonempty_Ioo.2 ?_⟩
    intro b hb
    exact ⟨f b, (hf b).2, hCa b hb⟩
  let aa : LimitStage := ⟨a, halim⟩
  have hgood : good aa := by
    intro b hb
    refine ⟨f b, ?_, (hf b).2⟩
    rw [ha]
    exact ⟨(hf b).1, hCa b hb⟩
  refine ⟨aa, (hL aa hgood).trans ?_⟩
  rw [ha]
  exact inter_subset_left

end TopologyByExample.OrdinalCombinatorics
