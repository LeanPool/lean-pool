/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 10

This generated certificate maps 23 windows of length 11 to 20 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift10
open Letter

private def windows (q : Fin 23) : List Letter :=
  ([[a, b, a, c, a, b, a, a, b, a, c],
    [b, a, c, a, b, a, a, b, a, c, a],
    [a, c, a, b, a, a, b, a, c, a, b],
    [c, a, b, a, a, b, a, c, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, b],
    [b, a, a, b, a, c, a, b, a, b, a],
    [a, a, b, a, c, a, b, a, b, a, c],
    [a, b, a, c, a, b, a, b, a, c, a],
    [b, a, c, a, b, a, b, a, c, a, b],
    [a, c, a, b, a, b, a, c, a, b, a],
    [c, a, b, a, b, a, c, a, b, a, a],
    [a, b, a, b, a, c, a, b, a, a, b],
    [b, a, b, a, c, a, b, a, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, c],
    [b, a, a, b, a, c, a, b, a, c, a],
    [a, a, b, a, c, a, b, a, c, a, b],
    [a, b, a, c, a, b, a, c, a, b, a],
    [b, a, c, a, b, a, c, a, b, a, a],
    [a, c, a, b, a, c, a, b, a, a, b],
    [c, a, b, a, c, a, b, a, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, a],
    [b, a, a, b, a, c, a, b, a, a, b],
    [a, a, b, a, c, a, b, a, a, b, a]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 23) : Option (Fin 23) × Option (Fin 23) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 0, some 1), (some 2, some 3),
      (some 13, some 14), (some 15, none), (some 16, some 17), (some 18, some 19),
      (some 7, some 8), (some 9, some 10), (some 11, some 12), (some 0, some 1),
      (some 2, some 3), (some 20, some 21), (some 22, none), (some 7, some 8), (some 9, some 10),
      (some 11, some 12)].getD q.val (none, none)

private def row (q : Fin 20) : Option (Fin 20) × Option (Fin 20) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 0, some 1), (some 2, some 3),
      (some 13, some 5), (some 14, none), (some 7, some 1), (some 15, some 16), (some 7, some 8),
      (some 11, some 12), (some 17, some 18), (some 19, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12)].getD q.val (none, none)

private def machine : Machine 20 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [c, a, b, a, b, a, c, a, b, a, a, b, a, c, b, b, a, a, b, a].getD q.val a

private def data : Windows 23 20 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 5, 14, 7, 1, 15, 16, 17, 18,
      19].getD q.val 0
  depth := 4

private theorem consistent : Consistent data 10 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 20) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, false, false],
      [true, false, true], [true, true, false], [true, false, false, false],
      [true, false, false, true], [true, false, true, false], [true, false, true, true],
      [true, true, false, false], [true, true, false, true], [true, false, true, false, false],
      [true, false, true, true, false], [true, true, false, true, false],
      [true, true, false, true, true], [true, true, false, true, false, false],
      [true, true, false, true, false, true],
      [true, true, false, true, true, false]].getD q.val []

private def tests : List (List Bool) := [[false, false], [], [false], [true], [false, true],
      [true, true]]

private def recover (tag : Nat) : Option (Fin 20) :=
  (([(1407, 0), (358, 1), (1641, 2), (310, 3), (1435, 4), (343, 5), (1389, 6), (1399, 7),
      (362, 8), (1653, 9), (294, 10), (1371, 11), (613, 12), (1439, 13), (1385, 14), (1689, 15),
      (278, 16), (1431, 17), (347, 18),
      (1381, 19)] : List (Nat × Fin 20)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 10 needs exactly 20 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 10 20 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift10
