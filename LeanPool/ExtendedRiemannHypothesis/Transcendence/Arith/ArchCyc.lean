/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Arch
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Shared.ModCyc

/-!
# Cyclotomic character on complex conjugations
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Arith

lemma modCyc_conjQ (n : ℕ) [NeZero n] :
    modCyc n conjQ = -1 := by
  apply Units.ext
  apply injective_tateChar
  rw [← gal_tateRoot, Units.val_neg, Units.val_one,
    show (-1:ZMod n) = ((-1:ℤ):ZMod n) by simp]
  apply Subtype.ext
  rw [coe_conjQ, coe_tateChar_intCast, coe_tateRoot, ← Complex.exp_conj]
  simp [map_ofNat]

lemma modCyc_archConj (n : ℕ) [NeZero n] (g : GQ) :
    modCyc n (archConj g) = -1 := by
  rw [archConj, map_mul, map_mul, map_inv, mul_comm _ (modCyc n conjQ),
    mul_assoc, inv_mul_cancel, mul_one, modCyc_conjQ]

end OAI.NumberTheory.Transcendence.Arith
