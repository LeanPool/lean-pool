/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 7

This generated certificate maps 17 windows of length 8 to 15 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift7
open Letter

private def windows (q : Fin 17) : List Letter :=
  ([[a, b, a, c, a, b, a, a],
    [b, a, c, a, b, a, a, b],
    [a, c, a, b, a, a, b, a],
    [c, a, b, a, a, b, a, c],
    [a, b, a, a, b, a, c, a],
    [b, a, a, b, a, c, a, b],
    [a, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, b],
    [b, a, c, a, b, a, b, a],
    [a, c, a, b, a, b, a, c],
    [c, a, b, a, b, a, c, a],
    [a, b, a, b, a, c, a, b],
    [b, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, c],
    [b, a, c, a, b, a, c, a],
    [a, c, a, b, a, c, a, b],
    [c, a, b, a, c, a, b, a]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 17) : Option (Fin 17) × Option (Fin 17) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 0, some 1), (some 2, some 3),
      (some 4, some 5), (some 6, none), (some 13, some 14), (some 15, some 16), (some 0, some 1),
      (some 2, some 3), (some 4, some 5), (some 6, none)].getD q.val (none, none)

private def row (q : Fin 15) : Option (Fin 15) × Option (Fin 15) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 0, some 1), (some 2, some 3),
      (some 4, some 5), (some 6, none), (some 13, some 8), (some 14, some 10), (some 0, some 1),
      (some 4, some 5)].getD q.val (none, none)

private def machine : Machine 15 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [a, b, a, c, a, b, a, b, a, c, a, b, a, c, b].getD q.val a

private def data : Windows 17 15 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 8, 14, 10].getD q.val 0
  depth := 4

private theorem consistent : Consistent data 7 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 15) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, false, false],
      [true, false, true], [true, true, false], [true, false, false, false],
      [true, false, false, true], [true, false, true, false], [true, false, true, true],
      [true, true, false, false], [true, true, false, true], [true, true, false, false, false],
      [true, true, false, true, false]].getD q.val []

private def tests : List (List Bool) := [[true], [], [true, true]]

private def recover (tag : Nat) : Option (Fin 15) :=
  (([(54, 0), (11, 1), (22, 2), (12, 3), (53, 4), (9, 5), (21, 6), (58, 7), (7, 8), (30, 9),
      (4, 10), (57, 11), (5, 12), (62, 13),
      (26, 14)] : List (Nat × Fin 15)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 7 needs exactly 15 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 7 15 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift7
