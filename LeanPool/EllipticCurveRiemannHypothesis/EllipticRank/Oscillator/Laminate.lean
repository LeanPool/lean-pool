/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Grid.Permute

/-! # Diagonal panel mask matrices -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.NF
open NSA

variable (k : NF) {I : Obj.{0}}

open scoped Classical in
/-- The internal diagonal matrix with ones exactly on the indices satisfying `p`. -/
@[internal] def panelMask (p : IPred I) : k.mat I I :=
  ★(Matrix.diagonal fun i => if p i then 1 else 0)

open scoped Classical in
theorem ok_panelMask (p : IPred I) : OK (k.panelMask p) := by
  standardize
  intro i j; by_cases h : i = j
  · subst j; rw [Matrix.diagonal_apply_eq]; split
    · exact isIntegral_one
    · exact isIntegral_zero
  · rw [Matrix.diagonal_apply_ne _ h]; exact isIntegral_zero

variable [hf : HFinite I]

open scoped Classical in
theorem ht_panelMask (p : IPred I) : ht (k.panelMask p) = 0 := by
  standardize with hf
  let := Fintype.ofFinite I
  refine le_antisymm (rowHt_le.mpr ⟨le_rfl, fun φ i => ?_⟩) (rowHt_nonneg _)
  by_cases h : p i <;> simp [Matrix.diagonal_apply,apply_ite,h]

open scoped Classical in
theorem price_panelMask (p : IPred I) : price (k.panelMask p) = 0 := by
  have ok := k.ok_panelMask p
  have clr : Clears (k.panelMask p) 1 (ht (k.panelMask p)) := by
    standardize with hf ok; exact ok.clear
  exact le_antisymm (clr.price.trans_eq (k.ht_panelMask p))
    (by standardize with hf; exact rowPrice_nonneg _)

end OAI.NumberTheory.RankCircuits.Square.NF
