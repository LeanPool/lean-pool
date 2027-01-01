/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 8

This generated certificate maps 19 windows of length 9 to 17 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift8
open Letter

private def windows (q : Fin 19) : List Letter :=
  ([[a, b, a, c, a, b, a, a, b],
    [b, a, c, a, b, a, a, b, a],
    [a, c, a, b, a, a, b, a, c],
    [c, a, b, a, a, b, a, c, a],
    [a, b, a, a, b, a, c, a, b],
    [b, a, a, b, a, c, a, b, a],
    [a, a, b, a, c, a, b, a, b],
    [a, b, a, c, a, b, a, b, a],
    [b, a, c, a, b, a, b, a, c],
    [a, c, a, b, a, b, a, c, a],
    [c, a, b, a, b, a, c, a, b],
    [a, b, a, b, a, c, a, b, a],
    [b, a, b, a, c, a, b, a, a],
    [a, a, b, a, c, a, b, a, c],
    [a, b, a, c, a, b, a, c, a],
    [b, a, c, a, b, a, c, a, b],
    [a, c, a, b, a, c, a, b, a],
    [c, a, b, a, c, a, b, a, a],
    [a, a, b, a, c, a, b, a, a]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 19) : Option (Fin 19) × Option (Fin 19) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 0, some 1), (some 2, some 3),
      (some 4, some 5), (some 13, none), (some 14, some 15), (some 16, some 17),
      (some 11, some 12), (some 0, some 1), (some 2, some 3), (some 4, some 5), (some 18, none),
      (some 11, some 12)].getD q.val (none, none)

private def row (q : Fin 17) : Option (Fin 17) × Option (Fin 17) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 0, some 1), (some 2, some 3),
      (some 4, some 5), (some 13, none), (some 7, some 14), (some 9, some 15),
      (some 11, some 12), (some 2, some 3), (some 16, none),
      (some 11, some 12)].getD q.val (none, none)

private def machine : Machine 17 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [b, a, c, a, b, a, b, a, c, a, b, a, a, c, b, a, a].getD q.val a

private def data : Windows 19 17 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 7, 14, 9, 15, 16].getD q.val 0
  depth := 4

private theorem consistent : Consistent data 8 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 17) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, false, false],
      [true, false, true], [true, true, false], [true, false, false, false],
      [true, false, false, true], [true, false, true, false], [true, false, true, true],
      [true, true, false, false], [true, true, false, true], [true, false, true, true, false],
      [true, true, false, false, true], [true, true, false, true, true],
      [true, true, false, true, true, false]].getD q.val []

private def tests : List (List Bool) := [[false], [], [true], [true, true]]

private def recover (tag : Nat) : Option (Fin 17) :=
  (([(90, 0), (23, 1), (158, 2), (6, 3), (121, 4), (37, 5), (89, 6), (86, 7), (31, 8), (150, 9),
      (11, 10), (101, 11), (21, 12), (93, 13), (27, 14), (5, 15),
      (85, 16)] : List (Nat × Fin 17)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 8 needs exactly 17 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 8 17 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift8
