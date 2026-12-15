/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

/- Added for the Lean Pool port of Freely290 v1.0.0. -/

module

public meta import Lean

/-! Source notation for 256-bit limbs of a packed certificate word. -/

public meta section

open Lean

/-- Either a single 256-bit limb or a run of identical limbs. -/
declare_syntax_cat freelyCertificateLimb
/-- A single unsigned limb, written as a numeral. -/
syntax num : freelyCertificateLimb
/-- A multiplicity followed by the unsigned limb to repeat. -/
syntax num " × " num : freelyCertificateLimb

/-- Read a natural numeral as 256-bit limbs, most significant first.
A multiplicity preceding a limb denotes a run of equal limbs. -/
macro "freelyPackedNat%[" limbs:freelyCertificateLimb,* "]" : term => do
  let radix := 2 ^ 256
  let mut value := 0
  for limb in limbs.getElems do
    let (multiplicity, word) ← match limb with
      | `(freelyCertificateLimb| $word:num) => pure (1, word)
      | `(freelyCertificateLimb| $count:num × $word:num) =>
        let some multiplicity := count.raw.isNatLit? |
          Macro.throwErrorAt count "expected a natural numeral"
        pure (multiplicity, word)
      | _ => Macro.throwUnsupported
    let some chunk := word.raw.isNatLit? |
      Macro.throwErrorAt word "expected a natural numeral"
    if chunk >= radix then
      Macro.throwErrorAt word "certificate limb exceeds 256 bits"
    if multiplicity == 1 then
      value := (value <<< 256) ||| chunk
    else
      let shift := 256 * multiplicity
      let place := 1 <<< shift
      value := (value <<< shift) + chunk * ((place - 1) / (radix - 1))
  pure (Syntax.mkNumLit (toString value))

end
