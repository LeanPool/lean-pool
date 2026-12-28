/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 9

This generated certificate maps 21 windows of length 10 to 19 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift9
open Letter

private def windows (q : Fin 21) : List Letter :=
  ([[a, b, a, c, a, b, a, a, b, a],
    [b, a, c, a, b, a, a, b, a, c],
    [a, c, a, b, a, a, b, a, c, a],
    [c, a, b, a, a, b, a, c, a, b],
    [a, b, a, a, b, a, c, a, b, a],
    [b, a, a, b, a, c, a, b, a, b],
    [a, a, b, a, c, a, b, a, b, a],
    [a, b, a, c, a, b, a, b, a, c],
    [b, a, c, a, b, a, b, a, c, a],
    [a, c, a, b, a, b, a, c, a, b],
    [c, a, b, a, b, a, c, a, b, a],
    [a, b, a, b, a, c, a, b, a, a],
    [b, a, b, a, c, a, b, a, a, b],
    [b, a, a, b, a, c, a, b, a, c],
    [a, a, b, a, c, a, b, a, c, a],
    [a, b, a, c, a, b, a, c, a, b],
    [b, a, c, a, b, a, c, a, b, a],
    [a, c, a, b, a, c, a, b, a, a],
    [c, a, b, a, c, a, b, a, a, b],
    [b, a, a, b, a, c, a, b, a, a],
    [a, a, b, a, c, a, b, a, a, b]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 21) : Option (Fin 21) × Option (Fin 21) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 0, some 1), (some 2, some 3),
      (some 4, some 13), (some 14, none), (some 15, some 16), (some 17, some 18),
      (some 9, some 10), (some 11, some 12), (some 0, some 1), (some 2, some 3),
      (some 4, some 19), (some 20, none), (some 9, some 10),
      (some 11, some 12)].getD q.val (none, none)

private def row (q : Fin 19) : Option (Fin 19) × Option (Fin 19) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 0, some 1), (some 2, some 3),
      (some 4, some 13), (some 6, none), (some 14, some 8), (some 15, some 16),
      (some 9, some 10), (some 0, some 1), (some 4, some 17), (some 18, none), (some 9, some 10),
      (some 11, some 12)].getD q.val (none, none)

private def machine : Machine 19 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [a, c, a, b, a, b, a, c, a, b, a, a, b, c, b, a, b, a, b].getD q.val a

private def data : Windows 21 19 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 6, 14, 8, 15, 16, 17,
      18].getD q.val 0
  depth := 4

private theorem consistent : Consistent data 9 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 19) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, false, false],
      [true, false, true], [true, true, false], [true, false, false, false],
      [true, false, false, true], [true, false, true, false], [true, false, true, true],
      [true, true, false, false], [true, true, false, true], [true, false, true, false, true],
      [true, true, false, false, false], [true, true, false, true, false],
      [true, true, false, true, true], [true, true, false, true, false, true],
      [true, true, false, true, true, false]].getD q.val []

private def tests : List (List Bool) := [[true], [], [true, true], [false]]

private def recover (tag : Nat) : Option (Fin 19) :=
  (([(103, 0), (78, 1), (86, 2), (72, 3), (229, 4), (137, 5), (102, 6), (111, 7), (70, 8),
      (91, 9), (68, 10), (165, 11), (74, 12), (141, 13), (107, 14), (85, 15), (136, 16),
      (133, 17), (106, 18)] : List (Nat × Fin 19)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 9 needs exactly 19 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 9 19 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift9
