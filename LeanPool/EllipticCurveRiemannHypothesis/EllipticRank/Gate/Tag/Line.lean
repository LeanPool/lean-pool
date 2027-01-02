/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Bridge.Link

/-! # Lines indexing the slots of a pair shape -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart

open Theater Frame
variable {t : Theater} {r : Shard}

open OAI.NumberTheory.RankCircuits.Spectrum

namespace Stage
variable (t : Stage)

open scoped Classical in
/-- Pairs of a row label and a stock slot. -/
abbrev Page (r) := t.RowLabel r × t.stock.slot

open scoped Classical in
/-- The additive map sending a pair label to its `pitch` values along the line `l` at row `i`, one
for each lane. -/
abbrev block (i : t.RowLabel r) (l : t.stock.slot) :
    (t.Pair r).Label →+ (t.Lane → t.R) where
  toFun x a := t.pitch r (a := t.Pair r) i (t.line r l a) x
  map_zero' := by funext a; cases a <;> rfl
  map_add' _ _ := by funext a; cases a <;> rfl

open scoped Classical in
/-- View register pair as blocks of lanes. -/
abbrev pages (r) : (t.Pair r).Label ≃ (t.Page r → t.Lane → t.R) where
  toFun x p := t.block p.1 p.2 x
  invFun f i := (fun z => ⟨f (i,z.1) (.inl z.2)⟩,fun z => ⟨f (i,z.1) (.inr z.2)⟩)
  left_inv _ := rfl
  right_inv _ := by funext _ a; cases a <;> rfl

open scoped Classical in
lemma line_cell (l a) : (t.Pair r).cell (t.line r l a) = t.stock.color l :=
  by cases a <;> rfl

open scoped Classical in
lemma line_cover (z : (t.Pair r).slot) : ∃ l a, t.line r l a = z := by
  rcases z with (⟨l,a⟩|⟨l,a⟩)
  · exact ⟨l,.inl a,rfl⟩
  · exact ⟨l,.inr a,rfl⟩

open scoped Classical in
/-- The site in the row of `i` at the colour of the stock slot `l`. -/
abbrev area (i : t.RowLabel r) (l : t.stock.slot) := t.site i.2 (t.stock.color l)

end Stage

end OAI.NumberTheory.EllipticRank.Gate
