/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.PrimeProductCheck

/-!
# Factored bitmap translations

A group of pairs with the same displacement lets all pairs reuse one shifted source bitmap.
The checker verifies the offsets in the plan against the offsets in the original row.
-/

@[expose] public section

namespace SmallGoldbach

open PrimeCoverage

/-- The displacement within each pair, followed by the starting offsets of those pairs.
A displacement of zero encodes singleton offsets. -/
abbrev TranslationPlan := List (Nat × List Nat)

/-- The anchor offsets described by a translation plan. -/
def planOffsets : TranslationPlan → List Nat
  | [] => []
  | (0, roots) :: groups => roots ++ planOffsets groups
  | (distance + 1, roots) :: groups =>
    (roots ++ roots.map (distance + 1 + ·)) ++ planOffsets groups

/-- Union of translated source bitmaps, sharing a bitmap for each displacement. -/
def factoredTranslations (bits : Nat) : TranslationPlan → Nat
  | [] => 0
  | (0, roots) :: groups => translates bits roots ||| factoredTranslations bits groups
  | (distance + 1, roots) :: groups =>
    translates (bits ||| (bits <<< (distance + 1))) roots ||| factoredTranslations bits groups

private theorem translates_append (bits : Nat) (left right : List Nat) :
    translates bits (left ++ right) = translates bits left ||| translates bits right := by
  induction left with
  | nil => simp [translates]
  | cons first rest ih => simp [translates, ih, Nat.or_assoc]

private theorem translates_shift (bits distance : Nat) (offsets : List Nat) :
    translates (bits <<< distance) offsets = translates bits (offsets.map (distance + ·)) := by
  induction offsets with
  | nil => rfl
  | cons first rest ih => simp [translates, ih, Nat.shiftLeft_add]

private theorem translates_or (left right : Nat) (offsets : List Nat) :
    translates (left ||| right) offsets = translates left offsets ||| translates right offsets := by
  induction offsets with
  | nil => simp [translates]
  | cons first rest ih =>
    simp only [translates, ih, Nat.shiftLeft_or_distrib]
    ac_rfl

private theorem testBit_translates (bits : Nat) (offsets : List Nat) (index : Nat) :
    (translates bits offsets).testBit index = true ↔
      ∃ offset ∈ offsets, offset ≤ index ∧ bits.testBit (index - offset) = true := by
  induction offsets with
  | nil => simp [translates]
  | cons first rest ih =>
    simp only [translates, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (⟨hle, hbit⟩ | ⟨offset, hmem, hle, hbit⟩)
      · exact ⟨first, Or.inl rfl, hle, hbit⟩
      · exact ⟨offset, Or.inr hmem, hle, hbit⟩
    · rintro ⟨offset, rfl | hmem, hle, hbit⟩
      · exact Or.inl ⟨hle, hbit⟩
      · exact Or.inr ⟨offset, hmem, hle, hbit⟩

private theorem testBit_translates_one (offsets : List Nat) (index : Nat) :
    (translates 1 offsets).testBit index = true ↔ index ∈ offsets := by
  rw [testBit_translates]
  constructor
  · rintro ⟨offset, hmem, hle, hbit⟩
    have hzero := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hbit
    have equality : offset = index := by omega
    exact equality ▸ hmem
  · intro hmem
    exact ⟨index, hmem, le_rfl, by simp⟩

private theorem translates_eq_of_offsets {first second : List Nat}
    (equalOffsets : translates 1 first = translates 1 second) (bits : Nat) :
    translates bits first = translates bits second := by
  have membership (offset : Nat) : offset ∈ first ↔ offset ∈ second := by
    rw [← testBit_translates_one first offset, ← testBit_translates_one second offset,
      equalOffsets]
  apply Nat.eq_of_testBit_eq
  intro index
  rw [Bool.eq_iff_iff]
  simp only [testBit_translates, membership]

private theorem factoredTranslations_eq (bits : Nat) (plan : TranslationPlan) :
    factoredTranslations bits plan = translates bits (planOffsets plan) := by
  induction plan with
  | nil => rfl
  | cons group rest ih =>
    obtain ⟨distance, roots⟩ := group
    cases distance with
    | zero => simp only [factoredTranslations, planOffsets, translates_append, ih]
    | succ distance =>
      simp only [factoredTranslations, planOffsets, translates_append, translates_or,
        translates_shift, ih]

/-- Check that the plan encodes the original offsets and covers the certified interval. -/
def checkFactoredRow (bits fac d halo origin : Nat) (row : Row)
    (plan : TranslationPlan) : Bool :=
  decide (translates 1 (planOffsets plan) = translates 1 (unpack row.count row.code)) &&
    checkRowUsing (fun source _ => factoredTranslations source plan) bits fac d halo origin row

private theorem checkRow_of_factored {bits fac d halo origin : Nat} {row : Row}
    {plan : TranslationPlan} (checked : checkFactoredRow bits fac d halo origin row plan = true) :
    checkRow bits fac d halo origin row = true := by
  obtain ⟨order, coverage⟩ := splitAnd checked
  have sameOffsets : translates 1 (planOffsets plan) = translates 1 (unpack row.count row.code) :=
    of_decide_eq_true order
  have sameTranslations (source : Nat) :
      factoredTranslations source plan = translates source (unpack row.count row.code) :=
    (factoredTranslations_eq _ _).trans (translates_eq_of_offsets sameOffsets source)
  simpa only [checkRow, checkRowUsing, sameTranslations] using coverage

/-- Check every row using the corresponding translation plan. -/
def checkFactoredRows (bits fac d halo : Nat) :
    Nat → List Row → List TranslationPlan → Bool
  | _, [], [] => true
  | origin, row :: rows, plan :: plans =>
    checkFactoredRow bits fac d halo origin row plan &&
      checkFactoredRows bits fac d halo (origin + 2 * row.width) rows plans
  | _, _, _ => false

private theorem checkRows_of_factored {bits fac d halo : Nat} {rows : List Row}
    {origin : Nat} {plans : List TranslationPlan}
    (checked : checkFactoredRows bits fac d halo origin rows plans = true) :
    checkRows bits fac d halo origin rows = true := by
  induction rows generalizing plans origin with
  | nil => rfl
  | cons row rows ih =>
    cases plans with
    | nil => simp [checkFactoredRows] at checked
    | cons plan plans =>
      obtain ⟨head, tail⟩ := splitAnd checked
      exact Bool.and_eq_true_iff.mpr ⟨checkRow_of_factored head, ih tail⟩

/-- Checked factored translations give binary Goldbach on the certified interval. -/
theorem checked_factored_prime_product_interval {bits base d exponent halo lo hi : Nat}
    (source : PrimeBitmap 3 bits) (divides : d.factorial ∣ base ^ exponent)
    (rows : List Row) (plans : List TranslationPlan) (lower : 6 ≤ lo) (even : lo % 2 = 0)
    (checked : checkFactoredRows bits base d halo lo rows plans = true)
    (upper : hi ≤ lo + 2 * span rows) : Covered lo hi :=
  checked_prime_product_interval source divides rows lower even (checkRows_of_factored checked)
    upper

end SmallGoldbach
