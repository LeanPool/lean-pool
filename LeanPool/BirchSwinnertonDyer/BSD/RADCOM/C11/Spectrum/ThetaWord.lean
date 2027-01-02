/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Spectrum.Channel
public import Mathlib.GroupTheory.FreeAbelianGroup

/-!
# Formal theta words

Signed sums of theta letters. In columns y₁,y₂ of the marked point,
a pair of channels a,b gives the letter θ(a·y₁+b·y₂).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

/-- A pair of channels. -/
abbrev PairChannel (ι : Type*) := Channel ι × Channel ι

/-- Formal signed sums of channel pairs, representing theta letters. -/
abbrev ThetaWord (ι : Type*) := FreeAddCommGroup (PairChannel ι)

variable {ι : Type*}

/-- The integer combination `z 0 • c.1 + z 1 • c.2` of a channel pair. -/
def zipChannel (z : Fin 2 → ℤ) (c : PairChannel ι) : Channel ι :=
  z 0 • c.1 + z 1 • c.2

/-- The channel obtained by casting an integer vector entrywise. -/
def Channel.ofInt (a : ι → ℤ) : Channel ι := fun i => ↑(a i)

@[simp] lemma Channel.ofInt_apply (a : ι → ℤ) (i) : Channel.ofInt a i = a i := rfl

end OAI.NumberTheory.BSD.RADCOM.C11
