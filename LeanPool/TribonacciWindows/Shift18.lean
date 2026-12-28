/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 18

This generated certificate maps 39 windows of length 19 to 28 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift18
open Letter

private def windows (q : Fin 39) : List Letter :=
  ([[a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 39) : Option (Fin 39) × Option (Fin 39) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 14), (some 15, some 16),
      (some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some 23),
      (some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 24, some 25), (some 26, some 27), (some 28, some 29), (some 30, some 31),
      (some 32, some 33), (some 34, none), (some 17, some 18), (some 19, none),
      (some 20, some 21), (some 22, some 23), (some 0, some 1), (some 2, some 3),
      (some 4, some 5), (some 6, none), (some 7, some 8), (some 35, some 36), (some 37, some 38),
      (some 17, some 18), (some 19, none), (some 20, some 21),
      (some 22, some 23)].getD q.val (none, none)

private def row (q : Fin 28) : Option (Fin 28) × Option (Fin 28) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 14), (some 2, some 15),
      (some 4, some 16), (some 17, none), (some 7, some 1), (some 18, some 19), (some 0, some 1),
      (some 2, some 3), (some 6, none), (some 20, some 21), (some 22, some 23),
      (some 4, some 24), (some 25, none), (some 4, some 16), (some 17, none), (some 7, some 1),
      (some 18, some 19), (some 26, some 10), (some 27, some 12), (some 4, some 16),
      (some 7, some 1)].getD q.val (none, none)

private def machine : Machine 28 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, c, b, a, c, a, a, b, a, c, c, a, b,
      c].getD q.val a

private def data : Windows 39 28 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 2, 15, 4, 16, 17, 7, 1, 18, 19,
      20, 21, 22, 23, 13, 14, 2, 3, 4, 24, 25, 26, 10, 27, 12].getD q.val 0
  depth := 5

private theorem consistent : Consistent data 18 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 28) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, false, false],
      [true, false, true], [true, true, false], [true, false, false, false],
      [true, false, false, true], [true, false, true, false], [true, false, true, true],
      [true, true, false, false], [true, true, false, true], [true, false, false, false, false],
      [true, false, false, false, true], [true, false, false, true, true],
      [true, false, true, false, true], [true, false, true, true, false],
      [true, true, false, true, false], [true, true, false, true, true],
      [true, false, true, false, true, false], [true, false, true, false, true, true],
      [true, false, true, true, false, false], [true, false, true, true, false, true],
      [true, true, false, true, false, true], [true, true, false, true, true, false],
      [true, true, false, true, false, true, false],
      [true, true, false, true, true, false, false]].getD q.val []

private def tests : List (List Bool) := [[true], [], [false, true], [true, true], [false],
      [false, true, true]]

private def recover (tag : Nat) : Option (Fin 28) :=
  (([(2713, 0), (1334, 1), (3415, 2), (1304, 3), (2789, 4), (2861, 5), (2645, 6), (2458, 7),
      (1335, 8), (3486, 9), (1332, 10), (2729, 11), (1845, 12), (2709, 13), (1338, 14),
      (1308, 15), (2346, 16), (2391, 17), (3423, 18), (1300, 19), (3478, 20), (1336, 21),
      (2725, 22), (1853, 23), (2605, 24), (2901, 25), (3482, 26),
      (2733, 27)] : List (Nat × Fin 28)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 18 needs exactly 28 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 18 28 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift18
