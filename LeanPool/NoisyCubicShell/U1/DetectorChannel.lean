/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The binary symmetric detector channel -/

@[expose] public section

namespace U1

open Finset

/-- The real sign of a Boolean flag, equal to one for `false` and minus one for `true`. -/
def sign (b : Bool) : ℝ :=
  if b then -1 else 1
/-- The binary symmetric detector mass `(1 + δ * sign b) / 2` assigned to flag `b`. -/
noncomputable def bsc (δ : ℝ) (b : Bool) :=
  (1 + δ * sign b) / 2

theorem detector_sum (δ : ℝ) : (∑ b : Bool, bsc δ b) = 1 := by simp [bsc, sign]; ring

theorem detector_first (δ : ℝ) : (∑ b : Bool, bsc δ b * sign b) = δ := by
  simp [bsc, sign]
  ring

theorem detector_nonneg (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) (b : Bool) : 0 ≤ bsc δ b :=
  by cases b <;> simp [bsc, sign] <;> linarith

end U1

namespace U1.OpenFace

/-- A binary value with addition modulo two for open-face readings. -/
abbrev Bit :=
  ZMod 2

/-- Convert a binary additive label to its physical sign. -/
def bitSign (b : Bit) : ℝ :=
  if b = 0 then 1 else -1

theorem bit_cases (a : Bit) : a = 0 ∨ a = 1 :=
  (show ∀ c : Bit, c = 0 ∨ c = 1 by decide) a

end U1.OpenFace

namespace U1.Chi

open U1.OpenFace

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The single original additive detector bit (true marks a flip). -/
def detectorBit (e : Bool) : Bit :=
  if e then 1 else 0

theorem bitSign_detectorBit (e : Bool) : bitSign (detectorBit e) = sign e := by
  cases e <;> simp [detectorBit, bitSign, sign]

theorem bitSign_bad (a : Bit) : bitSign a = sign (decide (a ≠ 0)) := by
  by_cases h : a = 0 <;> simp [h, bitSign, sign]

/-- Convert a detector flag to its additive bit, with inverse testing for a nonzero bit. -/
def detectorBitEquiv : Bool ≃ Bit where
  toFun := detectorBit
  invFun b := decide (b ≠ 0)
  left_inv b := by cases b <;> simp [detectorBit]
  right_inv b := by rcases bit_cases b with h | h <;> simp [h, detectorBit]

/-- Recode a noise realization when the clean word changes by the fixed bit word e. -/
def detectorFlipEquiv {W : Type*} (e : W → Bit) : (W → Bool) ≃ (W → Bool) :=
  (show Function.Involutive (fun y : W → Bool => fun w => Bool.xor (decide (e w ≠ 0)) (y w))
        by
        intro y
        funext w
        cases h : decide (e w ≠ 0) <;> cases hy : y w <;> simp [h, hy]).toPerm
    _

@[simp]
theorem detectorFlipEquiv_apply {W : Type*} (e : W → Bit) (y : W → Bool) (w : W) :
    detectorFlipEquiv e y w = Bool.xor (decide (e w ≠ 0)) (y w) :=
  rfl

theorem detectorBit_flip {W : Type*} (e : W → Bit) (y : W → Bool) (w : W) :
    detectorBit (detectorFlipEquiv e y w) = e w + detectorBit (y w) := by
  rcases bit_cases (e w) with h | h <;> cases hy : y w <;>
    simp [h, hy, detectorBit, show (1 : Bit) + 1 = 0 by decide]

end
end U1.Chi
