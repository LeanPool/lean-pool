/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 6

This generated certificate maps 15 windows of length 7 to 14 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift6
open Letter

private def windows (q : Fin 15) : List Letter :=
  ([[a, b, a, c, a, b, a],
    [b, a, c, a, b, a, a],
    [a, c, a, b, a, a, b],
    [c, a, b, a, a, b, a],
    [a, b, a, a, b, a, c],
    [b, a, a, b, a, c, a],
    [a, a, b, a, c, a, b],
    [b, a, c, a, b, a, b],
    [a, c, a, b, a, b, a],
    [c, a, b, a, b, a, c],
    [a, b, a, b, a, c, a],
    [b, a, b, a, c, a, b],
    [b, a, c, a, b, a, c],
    [a, c, a, b, a, c, a],
    [c, a, b, a, c, a, b]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 15) : Option (Fin 15) × Option (Fin 15) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 0, some 7),
      (some 8, some 9), (some 10, some 11), (some 2, some 3), (some 4, some 5), (some 6, none),
      (some 0, some 12), (some 13, some 14), (some 2, some 3), (some 4, some 5),
      (some 6, none)].getD q.val (none, none)

private def row (q : Fin 14) : Option (Fin 14) × Option (Fin 14) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 0, some 7),
      (some 8, some 9), (some 10, some 11), (some 2, some 3), (some 4, some 5), (some 6, none),
      (some 0, some 12), (some 8, some 13), (some 2, some 3),
      (some 6, none)].getD q.val (none, none)

private def machine : Machine 14 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [a, a, b, a, c, a, b, b, a, c, a, b, c, b].getD q.val a

private def data : Windows 15 14 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 8, 13].getD q.val 0
  depth := 3

private theorem consistent : Consistent data 6 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 14) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, false, false],
      [true, false, true], [true, true, false], [true, false, false, true],
      [true, false, true, false], [true, false, true, true], [true, true, false, false],
      [true, true, false, true], [true, true, false, false, true],
      [true, true, false, true, true]].getD q.val []

private def tests : List (List Bool) := [[true], [], [false, false], [false]]

private def recover (tag : Nat) : Option (Fin 14) :=
  (([(85, 0), (181, 1), (217, 2), (148, 3), (94, 4), (119, 5), (90, 6), (185, 7), (213, 8),
      (156, 9), (87, 10), (122, 11), (189, 12),
      (152, 13)] : List (Nat × Fin 14)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 6 needs exactly 14 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 6 14 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift6
