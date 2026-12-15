/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

import LeanPool.ExtendedRiemannHypothesis.Pressure.Mask.Theorem
public import LeanPool.ExtendedRiemannHypothesis.Reflection.FrobRead.Cover
public import LeanPool.ExtendedRiemannHypothesis.Activation.MaskPrice.Basic
import LeanPool.ExtendedRiemannHypothesis.Reflection.FrobRead.Propagation

/-!
# Frobenius read extraction for masks
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

attribute [local instance] Mask.law

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} [Fact q.Prime]
    {K L α : Type} [Field K] [Finite L] [Nonempty L] [Finite α]

/-- Frobenius read extraction (`r:frobread`) in mask price form:
an exact copy of a signal with a covering read costs at most
a constant divided by the scale. -/
public theorem Pricing.maskPrice_frob (P : Pricing (ZMod q) K)
    {t : ℝ} (ht : 0 < t)
    {V : View Plane L} {M : α → Mask} {x : α → L → ZMod q}
    (hM : ∀ i, (M i).profile 0 < 0)
    {z : L → ZMod q} {f : PL} (hz : (V.maskBose M x).Read (Signal.C z) f)
    {A : ℝ} (hA : 0 < A) {v : Plane} (h : FrobCover q f v A) :
    P.maskPrice t (V ⊔ View.copy v z) M x ≤ P.maskPrice t V M x + A * q / t := by
  let := Fintype.ofFinite α
  have hf : ((V ⊔ View.copy v z).maskBose M x).press P t ≤
      (V.maskBose M x).press P t + (A * q / t : ℝ) :=
    Bose.press_frob _ P ht 1 hz hA h
  rwa [P.press_maskBose ht _ hM, P.press_maskBose ht _ hM, ← EReal.coe_add, EReal.coe_le_coe_iff,
    add_right_comm _ _ (A * q / t), add_le_add_iff_right] at hf

end OAI.NumberTheory.ExtendedRiemannHypothesis
