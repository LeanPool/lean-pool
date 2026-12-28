/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 19

This generated certificate maps 41 windows of length 20 to 31 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift19
open Letter

private def windows (q : Fin 41) : List Letter :=
  ([[a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a,
      b]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 41) : Option (Fin 41) × Option (Fin 41) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 14), (some 15, some 16),
      (some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some 23),
      (some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 24),
      (some 25, some 26), (some 27, some 28), (some 29, some 30), (some 31, some 32),
      (some 33, some 34), (some 35, none), (some 15, some 16), (some 17, some 18),
      (some 19, none), (some 20, some 21), (some 22, some 23), (some 0, some 1),
      (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 36), (some 37, some 38),
      (some 39, some 40), (some 15, some 16), (some 17, some 18), (some 19, none),
      (some 20, some 21), (some 22, some 23)].getD q.val (none, none)

private def row (q : Fin 31) : Option (Fin 31) × Option (Fin 31) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 1), (some 14, some 3),
      (some 15, some 16), (some 17, none), (some 7, some 18), (some 19, some 20),
      (some 0, some 1), (some 4, some 5), (some 7, some 21), (some 22, some 23),
      (some 24, some 12), (some 2, some 3), (some 25, some 26), (some 27, none),
      (some 14, some 3), (some 15, some 16), (some 17, none), (some 7, some 18),
      (some 7, some 28), (some 9, some 29), (some 11, some 30), (some 14, some 3),
      (some 17, none), (some 19, some 20)].getD q.val (none, none)

private def machine : Machine 31 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [a, a, b, a, c, a, b, a, c, a, b, a, a, b, c, b, a, b, c, a, b, a, b, a, c, c, a,
      b, b, c, b].getD q.val a

private def data : Windows 41 31 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 1, 14, 3, 15, 16, 17, 7, 18, 19,
      20, 21, 22, 23, 24, 12, 13, 1, 2, 3, 25, 26, 27, 28, 9, 29, 11, 30].getD q.val 0
  depth := 5

private theorem consistent : Consistent data 19 where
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
      [true, true, false, false], [true, true, false, true], [true, false, false, false, false],
      [true, false, false, true, false], [true, false, true, false, false],
      [true, false, true, false, true], [true, false, true, true, false],
      [true, true, false, false, true], [true, true, false, true, false],
      [true, true, false, true, true], [true, false, true, false, false, true],
      [true, false, true, false, true, false], [true, false, true, false, true, true],
      [true, false, true, true, false, false], [true, true, false, true, false, false],
      [true, true, false, true, false, true], [true, true, false, true, true, false],
      [true, true, false, true, false, false, true],
      [true, true, false, true, false, true, true],
      [true, true, false, true, true, false, true]].getD q.val []

private def tests : List (List Bool) := [[false, false], [], [false], [true], [true, false],
      [false, true, false], [true, true]]

private def recover (tag : Nat) : Option (Fin 31) :=
  (([(6741, 0), (1639, 1), (11641, 2), (1061, 3), (7134, 4), (2710, 5), (10585, 6), (6757, 7),
      (1663, 8), (7781, 9), (1067, 10), (6870, 11), (1687, 12), (6745, 13), (11645, 14),
      (7002, 15), (2662, 16), (10617, 17), (1647, 18), (15733, 19), (1065, 20), (1655, 21),
      (7785, 22), (1063, 23), (6878, 24), (7070, 25), (2774, 26), (10649, 27), (1659, 28),
      (1071, 29), (1691, 30)] : List (Nat × Fin 31)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 19 needs exactly 31 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 19 31 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift19
