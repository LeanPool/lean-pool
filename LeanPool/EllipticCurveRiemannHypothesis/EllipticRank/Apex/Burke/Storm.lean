/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Burke.Strip
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Burke.Paint

/-! # Storms of rain and drain -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke

open scoped Classical in
/-- Bulk resources among global slots. -/
structure Patch (I : Type) (l m n : ℕ) where
  /-- The global slot in `I` assigned to each pair in `Fin l` and `Fin n`. -/
  x : Fin l → Fin n → I
  /-- The global slot in `I` assigned to each pair in `Fin l` and `Fin m`. -/
  y : Fin l → Fin m → I
  ix {i j i' j'} : x i j = x i' j' → i=i' ∧ j=j'
  iy {i k i' k'} : y i k = y i' k' → i=i' ∧ k=k'
  ne (i j r k) : x i j ≠ y r k

namespace Patch

variable {I : Type} {l m n : ℕ} (P : Patch I l m n)

open scoped Classical in
/-- Maximum marks on this patch. -/
def win (z : State I) : ℕ := bonus (fun i j => z (P.x i j)) (fun i k => z (P.y i k))

open scoped Classical in
theorem win_mono : Monotone P.win :=
  fun _ _ h => bonus_mono (fun _ _ => h _) (fun _ _ => h _)

open scoped Classical in
/-- Add boundary data. -/
abbrev World (I : Type) (l m n : ℕ) := I ⊕ (Fin l ⊕ Fin m ⊕ Fin n)

open scoped Classical in
/-- Y strip (rain). -/
def first : Strip (World I l m n) l m where
  v := Sum.inr ∘ Sum.inl
  h := Sum.inr ∘ Sum.inr ∘ Sum.inl
  bulk i := Sum.inl ∘ P.y i
  iv := by simp [Function.Injective]
  ih := by simp [Function.Injective]
  ib e := P.iy (Sum.inl.inj e)
  vh := by simp
  bv := by simp
  bh := by simp

open scoped Classical in
/-- X strip (drain). -/
def last : Strip (World I l m n) l n where
  v := Sum.inr ∘ Sum.inl
  h := Sum.inr ∘ Sum.inr ∘ Sum.inr
  bulk i := Sum.inl ∘ P.x i
  iv := by simp [Function.Injective]
  ih := by simp [Function.Injective]
  ib e := P.ix (Sum.inl.inj e)
  vh := by simp
  bv := by simp
  bh := by simp

variable (z : State (World I l m n))

open scoped Classical in
/-- The state `P.first.flow .rain z` obtained from `z` by the rain flow of the first strip. -/
def middle := P.first.flow .rain z

open scoped Classical in
/-- State after both sweeps. -/
def season := P.last.flow .drain (P.middle z)

open scoped Classical in
theorem middle_h (j) : P.middle z (P.last.h j) = z (P.last.h j) :=
  P.first.outside .rain _ (by simp [last,first]) (by simp [last,first])
    (by simp [last,first])

open scoped Classical in
theorem middle_x (i j) : P.middle z (P.last.bulk i j) = z (P.last.bulk i j) :=
  P.first.outside .rain _ (by simp [last,first]) (by simp [last,first])
    (by simp [last,first,P.ne])

open scoped Classical in
/-- Glue rain and drain heights. -/
def colors : Colors (fun i j => z (P.last.bulk i j)) (fun i k => z (P.first.bulk i k)) where
  before := P.first.level .rain 0 z
  after := P.last.level .drain (P.first.level .rain 0 z (Fin.last m) 0) (P.middle z)
  mid i := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [Strip.level_succ,Strip.level_succ,ih]
      rfl
  origin := rfl
  bStep i k := P.first.rain k i 0 z
  aStep i j := by rw [Strip.drain,middle_x]
  bDown k := by rw [Fin.antitone_iff_succ_le]; intro; rw [Strip.level_succ]; omega
  aDown k := by rw [Fin.antitone_iff_succ_le]; intro; rw [Strip.level_succ]; omega
  bNext i := by rw [Fin.monotone_iff_le_succ]; intro; rw [Strip.level_next]; simp [Strip.δ]
  aNext i := by rw [Fin.antitone_iff_succ_le]; intro; rw [Strip.level_next]; simp [Strip.δ]

open scoped Classical in
/-- The sum over `k` of the values `z (P.first.h k)` as real numbers. -/
def drops := ∑ k, (z (P.first.h k) : ℝ)
open scoped Classical in
/-- The sum over `j` of the values `z (P.last.h j)` as real numbers. -/
def drains := ∑ j, (z (P.last.h j) : ℝ)
open scoped Classical in
/-- The sum over `i` of the real values `P.season z (P.last.v i)`. -/
def exit := ∑ i, (P.season z (P.last.v i) : ℝ)

open scoped Classical in
/-- Loss controlled by bottom-right height deficit: compare total
rain top increments against total drain top decrements and final
vertical decrements. -/
theorem gather :
    (∑ i, ∑ j, (z (P.last.bulk i j) : ℝ)) ≤ P.win (z ∘ Sum.inl) +
      max (P.drains z + P.exit z - P.drops z) 0 * n := by
  have base : -((P.colors z).bot : ℝ) = P.drains z + P.exit z - P.drops z := by
    simp only [Colors.bot,colors]
    rw [Strip.last_base,Strip.last_top,Strip.last_top]
    simp_rw [middle_h]
    simp [Strip.δ,drains,drops,exit,season]
    ring
  have earn := (P.colors z).earned
  rw [←base, ← Int.cast_neg, ←Int.cast_zero (R := ℝ), ←Int.cast_max,
    show max (-(P.colors z).bot) 0 = ((-(P.colors z).bot).toNat:ℤ) by simp]
  exact_mod_cast earn

end Patch
end Burke
end OAI.NumberTheory.EllipticRank.Apex
