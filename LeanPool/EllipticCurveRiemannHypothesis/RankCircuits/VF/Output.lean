/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Archive.Lane
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Sheets
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.Flag

/-! # Output flags on slot and section objects -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

/-- Candidate VF output for a fixed archive.
Slot flags and section flags; also legal families of outputs.
Use together with `Dawn` for a coherent array. -/
structure Output (z : Archive) where
  /-- The output flag of the main slot object for each slot `s`. -/
  Y (s : Slot) : (z.main.X s).Flag
  /-- The output flag of the main section object for each standard-part real `x`. -/
  K (x : ℝˢ) : (z.main.V x).Flag
  legalY : Legal Y := by legal
  legalK : Legal K := by legal

namespace Output

/-- The underlying space `S` of a law on `α`. -/
abbrev fiber (α : Type*) {S : Space} [_law : Law α S] := S

variable {z : Archive}

/-- The space underlying the law on pairs of flag families, one over slots and one over sections. -/
abbrev space (z : Archive) :=
  fiber ((∀ s, (z.main.X s).Flag) × (∀ x, (z.main.V x).Flag))

instance : Law (Output z) (space z) :=
  Law.pull fun a => (a.Y,a.K)

instance : AllLegal (Output z) :=
  ⟨fun a I => ⟨a.legalY I,a.legalK I⟩⟩

@[legal] theorem legal_mk : Legal (@mk z) := by
  legal_intro I y hy k hk p hp q hq
  exact ⟨hy,hk⟩

@[legal] theorem legal_Y : Legal (@Y z) := by
  legal_intro I o ho
  exact ho.1

@[legal] theorem legal_K : Legal (@K z) := by
  legal_intro I o ho
  exact ho.2

instance : Zero (Output z) := ⟨{ Y := fun _ => 0, K := fun _ => 0 }⟩

@[simp] theorem Y_zero (s) : (0 : Output z).Y s = 0 := rfl
@[simp] theorem K_zero (x) : (0 : Output z).K x = 0 := rfl

instance : Inhabited (Output z) := ⟨0⟩

end Output
end OAI.NumberTheory.RankCircuits.VF
