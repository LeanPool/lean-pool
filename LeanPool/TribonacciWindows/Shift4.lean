/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 4

This generated certificate maps 11 windows of length 5 to 10 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift4
open Letter

private def windows (q : Fin 11) : List Letter :=
  ([[a, b, a, c, a],
    [b, a, c, a, b],
    [a, c, a, b, a],
    [c, a, b, a, a],
    [a, b, a, a, b],
    [b, a, a, b, a],
    [a, a, b, a, c],
    [c, a, b, a, b],
    [a, b, a, b, a],
    [b, a, b, a, c],
    [c, a, b, a, c]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 11) : Option (Fin 11) × Option (Fin 11) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 0, some 1),
      (some 2, some 7), (some 8, some 9), (some 6, none), (some 0, some 1), (some 2, some 10),
      (some 6, none)].getD q.val (none, none)

private def row (q : Fin 10) : Option (Fin 10) × Option (Fin 10) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 0, some 1),
      (some 2, some 7), (some 0, some 8), (some 6, none), (some 2, some 9),
      (some 6, none)].getD q.val (none, none)

private def machine : Machine 10 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [a, b, a, a, b, a, c, b, c, c].getD q.val a

private def data : Windows 11 10 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 0, 8, 9].getD q.val 0
  depth := 3

private theorem consistent : Consistent data 4 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 10) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, false, false],
      [true, false, true], [true, true, false], [true, false, true, true],
      [true, true, false, true], [true, true, false, true, true]].getD q.val []

private def tests : List (List Bool) := [[true], [], [false, false]]

private def recover (tag : Nat) : Option (Fin 10) :=
  (([(22, 0), (41, 1), (21, 2), (20, 3), (26, 4), (38, 5), (31, 6), (24, 7), (47, 8),
      (28, 9)] : List (Nat × Fin 10)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 4 needs exactly 10 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 4 10 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift4
