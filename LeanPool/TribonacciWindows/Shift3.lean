/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 3

This generated certificate maps 9 windows of length 4 to 8 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift3
open Letter

private def windows (q : Fin 9) : List Letter :=
  ([[a, b, a, c],
    [b, a, c, a],
    [a, c, a, b],
    [c, a, b, a],
    [a, b, a, a],
    [b, a, a, b],
    [a, a, b, a],
    [a, b, a, b],
    [b, a, b, a]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 9) : Option (Fin 9) × Option (Fin 9) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 0, some 1),
      (some 2, some 3), (some 7, some 8), (some 0, some 1),
      (some 2, some 3)].getD q.val (none, none)

private def row (q : Fin 8) : Option (Fin 8) × Option (Fin 8) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 0, some 1),
      (some 2, some 3), (some 7, some 1), (some 0, some 1)].getD q.val (none, none)

private def machine : Machine 8 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [c, a, b, a, a, b, a, b].getD q.val a

private def data : Windows 9 8 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 1].getD q.val 0
  depth := 2

private theorem consistent : Consistent data 3 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 8) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, false, false],
      [true, false, true], [true, true, false], [true, true, false, false]].getD q.val []

private def tests : List (List Bool) := [[false], [], [false, false]]

private def recover (tag : Nat) : Option (Fin 8) :=
  (([(63, 0), (22, 1), (57, 2), (37, 3), (55, 4), (26, 5), (54, 6),
      (59, 7)] : List (Nat × Fin 8)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 3 needs exactly 8 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 3 8 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift3
