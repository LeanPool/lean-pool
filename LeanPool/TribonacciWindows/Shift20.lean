/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 20

This generated certificate maps 43 windows of length 21 to 31 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift20
open Letter

private def windows (q : Fin 43) : List Letter :=
  ([[a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b,
      a]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 43) : Option (Fin 43) × Option (Fin 43) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 14), (some 15, some 16),
      (some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some 23),
      (some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 24, some 25),
      (some 26, some 27), (some 28, some 29), (some 30, some 31), (some 32, some 33),
      (some 34, some 35), (some 36, none), (some 13, some 14), (some 15, some 16),
      (some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some 23),
      (some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 37, some 38),
      (some 39, some 40), (some 41, some 42), (some 13, some 14), (some 15, some 16),
      (some 17, some 18), (some 19, none), (some 20, some 21),
      (some 22, some 23)].getD q.val (none, none)

private def row (q : Fin 31) : Option (Fin 31) × Option (Fin 31) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 0, some 13), (some 2, some 14),
      (some 15, some 16), (some 6, none), (some 17, some 18), (some 19, some 20),
      (some 2, some 3), (some 6, none), (some 21, some 22), (some 23, some 3), (some 0, some 1),
      (some 2, some 3), (some 24, some 25), (some 26, none), (some 0, some 13),
      (some 2, some 14), (some 15, some 16), (some 27, some 8), (some 28, some 10),
      (some 29, some 30), (some 0, some 13), (some 15, some 16), (some 17, some 18),
      (some 19, some 20)].getD q.val (none, none)

private def machine : Machine 31 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [a, b, a, c, a, b, a, c, a, b, a, a, b, c, b, a, b, c, a, b, a, a, b, a, a, b, a,
      b, c, b, a].getD q.val a

private def data : Windows 43 31 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 2, 14, 15, 16, 6, 17, 18, 19,
      20, 21, 22, 23, 3, 11, 12, 0, 1, 2, 3, 24, 25, 26, 27, 8, 28, 10, 29, 30].getD q.val 0
  depth := 5

private theorem consistent : Consistent data 20 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 31) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, false, false],
      [true, false, true], [true, true, false], [true, false, false, false],
      [true, false, false, true], [true, false, true, false], [true, false, true, true],
      [true, true, false, false], [true, true, false, true], [true, false, false, false, true],
      [true, false, false, true, true], [true, false, true, false, false],
      [true, false, true, false, true], [true, true, false, false, false],
      [true, true, false, false, true], [true, true, false, true, false],
      [true, true, false, true, true], [true, false, true, false, false, false],
      [true, false, true, false, false, true], [true, false, true, false, true, false],
      [true, true, false, true, false, false], [true, true, false, true, false, true],
      [true, true, false, true, true, false], [true, true, false, true, false, false, false],
      [true, true, false, true, false, true, false],
      [true, true, false, true, true, false, false],
      [true, true, false, true, true, false, true]].getD q.val []

private def tests : List (List Bool) := [[true], [], [true, true], [false, false, true], [false],
      [false, false]]

private def recover (tag : Nat) : Option (Fin 31) :=
  (([(1462, 0), (1355, 1), (3542, 2), (1356, 3), (1957, 4), (1673, 5), (3478, 6), (1471, 7),
      (1350, 8), (1530, 9), (1348, 10), (1973, 11), (1609, 12), (1359, 13), (1352, 14),
      (1446, 15), (1419, 16), (1470, 17), (1351, 18), (2522, 19), (2372, 20), (1463, 21),
      (1354, 22), (1526, 23), (1701, 24), (1929, 25), (3733, 26), (1467, 27), (1534, 28),
      (1977, 29), (1605, 30)] : List (Nat × Fin 31)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 20 needs exactly 31 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 20 31 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift20
