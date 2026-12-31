/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import Lean

/-! # FastHex

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace SmallGoldbach
open Lean Elab Term

private meta def decodeHex (bytes : ByteArray) (offset count : Nat) : Option Nat := do
  if _ : count ≤ 16 then
    let mut value := 0
    for i in [offset:offset + count] do
      let c := bytes[i]!.toNat
      let digit ← if 48 ≤ c && c ≤ 57 then some (c - 48)
        else if 97 ≤ c && c ≤ 102 then some (c - 87) else none
      value := (value <<< 4) + digit
    return value
  else
    let leftCount := count / 2
    let rightCount := count - leftCount
    let left ← decodeHex bytes offset leftCount
    let right ← decodeHex bytes (offset + leftCount) rightCount
    return (left <<< (4 * rightCount)) + right
termination_by count
decreasing_by all_goals omega

/-- Elaborate a long lowercase hexadecimal string to an ordinary natural-number literal. -/
elab "packedHex% " s:str : term => do
  let bytes := s.getString.toUTF8
  if bytes.size = 0 then throwErrorAt s "expected hexadecimal digits"
  let some value := decodeHex bytes 0 bytes.size | throwErrorAt s "invalid hexadecimal digits"
  return mkNatLit value

/-- Join the string literals that page macros expand to. Splitting a long literal into pages keeps
every command short, and joining them again before elaboration leaves its value unchanged. -/
meta def joinStringPages (pages : Array Term) : MacroM StrLit := do
  let chunks ← pages.mapM fun page => do
    let some digits := (← expandMacro? page).bind Syntax.isStrLit?
      | Macro.throwErrorAt page "expected a string page"
    return digits
  return Syntax.mkStrLit (String.join chunks.toList)

/-- Elaborate the hexadecimal digits in a list of string pages to one natural-number literal. -/
macro "packedHexPages% " "[" pages:term,+ "]" : term => do
  `(packedHex% $(← joinStringPages pages.getElems))

/-- Splice the array literals that page macros expand to into one array literal. -/
macro "arrayPages% " "[" pages:term,+ "]" : term => do
  let elements ← pages.getElems.foldlM (init := #[]) fun elements page => do
    let some literal ← expandMacro? page | Macro.throwErrorAt page "expected an array page"
    let `(#[$entries,*]) := literal | Macro.throwErrorAt page "expected an array page"
    return elements ++ entries.getElems
  `(#[$elements,*])

end SmallGoldbach
