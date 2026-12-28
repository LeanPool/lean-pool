/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 5

This generated certificate maps 13 windows of length 6 to 12 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift5
open Letter

private def windows (q : Fin 13) : List Letter :=
  ([[a, b, a, c, a, b],
    [b, a, c, a, b, a],
    [a, c, a, b, a, a],
    [c, a, b, a, a, b],
    [a, b, a, a, b, a],
    [b, a, a, b, a, c],
    [a, a, b, a, c, a],
    [a, c, a, b, a, b],
    [c, a, b, a, b, a],
    [a, b, a, b, a, c],
    [b, a, b, a, c, a],
    [a, c, a, b, a, c],
    [c, a, b, a, c, a]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 13) : Option (Fin 13) × Option (Fin 13) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 0, some 1),
      (some 7, some 8), (some 9, some 10), (some 4, some 5), (some 6, none), (some 0, some 1),
      (some 11, some 12), (some 4, some 5), (some 6, none)].getD q.val (none, none)

private def row (q : Fin 12) : Option (Fin 12) × Option (Fin 12) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 0, some 1),
      (some 7, some 8), (some 9, some 10), (some 4, some 5), (some 6, none), (some 0, some 1),
      (some 11, some 8), (some 4, some 5)].getD q.val (none, none)

private def machine : Machine 12 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [b, a, a, b, a, c, a, b, a, c, a, c].getD q.val a

private def data : Windows 13 12 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 8].getD q.val 0
  depth := 3

private theorem consistent : Consistent data 5 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 12) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, false, false],
      [true, false, true], [true, true, false], [true, false, true, false],
      [true, false, true, true], [true, true, false, false], [true, true, false, true],
      [true, true, false, true, false]].getD q.val []

private def tests : List (List Bool) := [[], [true], [false, false], [false]]

private def recover (tag : Nat) : Option (Fin 12) :=
  (([(166, 0), (89, 1), (109, 2), (114, 3), (165, 4), (151, 5), (229, 6), (110, 7), (113, 8),
      (167, 9), (213, 10),
      (111, 11)] : List (Nat × Fin 12)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 5 needs exactly 12 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 5 12 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift5
