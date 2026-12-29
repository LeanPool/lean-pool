/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public meta import Lean.Elab.Term

/-! # Natural-number literals for packed certificate data -/

public section

namespace Sun273568.D

open Lean Elab Term

private meta def hexDigit (digit : Char) : Option Nat :=
  if '0' ≤ digit ∧ digit ≤ '9' then some (digit.toNat - '0'.toNat)
  else if 'a' ≤ digit ∧ digit ≤ 'f' then some (digit.toNat - 'a'.toNat + 10)
  else none

/-- Read a decimal run length up to its closing slash. -/
private meta def runLength (remaining : List Char) (count : Nat) :
    Option (Nat × List Char) :=
  match remaining with
  | '/' :: rest => some (count, rest)
  | digit :: rest =>
    if '0' ≤ digit ∧ digit ≤ '9' then
      runLength rest (10 * count + digit.toNat - '0'.toNat)
    else none
  | [] => none

/-- Decode hexadecimal data, allowing `z<count>/` for zero digits
and `g<count>/` for repeated hexadecimal `f` digits. -/
private meta def appendDigits (value trailing count : Nat) : Nat :=
  (value <<< (4 * count)) + trailing

private meta def decodeRuns : Nat → List Char → Nat → Nat → Nat → Option Nat
  | _, [], value, trailing, count => some (appendDigits value trailing count)
  | 0, _ :: _, _, _, _ => none
  | fuel + 1, digit :: rest, value, trailing, count =>
    if digit = 'z' ∨ digit = 'g' then do
      let (run, rest) ← runLength rest 0
      let width := 4 * run
      let fill := if digit = 'z' then 0 else (1 <<< width) - 1
      let value := (appendDigits value trailing count <<< width) + fill
      decodeRuns fuel rest value 0 0
    else do
      let next ← hexDigit digit
      let trailing := (trailing <<< 4) + next
      if count = 11 then
        decodeRuns fuel rest (appendDigits value trailing 12) 0 0
      else
        decodeRuns fuel rest value trailing (count + 1)

/-- Elaborate a run-length encoded bitset as a natural-number literal. -/
elab "sunMask%" "[" fragments:str,* "]" : term => do
  let raw := String.join (fragments.getElems.toList.map (·.getString))
  let some value := decodeRuns raw.length raw.toList 0 0 0 |
    throwError "Malformed hexadecimal bitset"
  return mkRawNatLit value

end Sun273568.D
