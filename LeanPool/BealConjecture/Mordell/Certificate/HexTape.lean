/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public meta import Lean.Elab.Tactic.ElabTerm

/-! # Hexadecimal tapes for the Mordell certificate

The term elaborator translates a string to a natural number literal. The tape
contains witnesses only. The Mordell checker verifies the resulting literal in
the kernel.
-/

open Lean Elab Term

namespace OAI.NumberTheory.Beal.Mordell

public meta section

/-- Read an unprefixed lower-case hexadecimal tape as a natural number literal. -/
elab "hex_tape " digits:str : term => do
  let mut value := 0
  for character in digits.getString.toList do
    let digit ←
      if '0' ≤ character && character ≤ '9' then
        pure (character.toNat - '0'.toNat)
      else if 'a' ≤ character && character ≤ 'f' then
        pure (character.toNat - 'a'.toNat + 10)
      else
        throwErrorAt digits "expected a lower-case hexadecimal digit"
    value := 16 * value + digit
  return mkNatLit value

end

end OAI.NumberTheory.Beal.Mordell
