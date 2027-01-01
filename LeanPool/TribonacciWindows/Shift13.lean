/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 13

This generated certificate maps 29 windows of length 14 to 25 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift13
open Letter

private def windows (q : Fin 29) : List Letter :=
  ([[a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, a, b],
    [c, a, b, a, a, b, a, c, a, b, a, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, a, b, a, c],
    [b, a, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, a, b, a, c, a, b, a, a, b, a, c, a, b]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 29) : Option (Fin 29) × Option (Fin 29) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 0, some 13), (some 14, some 15),
      (some 16, some 17), (some 18, none), (some 19, some 20), (some 21, some 22),
      (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8), (some 9, some 10),
      (some 11, some 12), (some 0, some 23), (some 24, some 25), (some 26, some 27),
      (some 28, none), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12)].getD q.val (none, none)

private def row (q : Fin 25) : Option (Fin 25) × Option (Fin 25) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 0, some 13), (some 2, some 14),
      (some 4, some 15), (some 16, none), (some 17, some 18), (some 19, some 20),
      (some 2, some 3), (some 6, none), (some 9, some 10), (some 11, some 12), (some 0, some 21),
      (some 22, some 23), (some 24, some 15), (some 16, none), (some 2, some 3),
      (some 4, some 5), (some 6, none), (some 7, some 8)].getD q.val (none, none)

private def machine : Machine 25 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [a, b, a, c, a, b, a, a, b, a, c, a, b, c, b, a, b, a, c, a, b, a, b, a,
      c].getD q.val a

private def data : Windows 29 25 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 2, 14, 4, 15, 16, 17, 18, 19, 20,
      21, 22, 23, 24, 15, 16].getD q.val 0
  depth := 5

private theorem consistent : Consistent data 13 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 25) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, false, false],
      [true, false, true], [true, true, false], [true, false, false, false],
      [true, false, false, true], [true, false, true, false], [true, false, true, true],
      [true, true, false, false], [true, true, false, true], [true, false, false, false, true],
      [true, false, false, true, true], [true, false, true, false, true],
      [true, false, true, true, false], [true, true, false, false, false],
      [true, true, false, false, true], [true, true, false, true, false],
      [true, true, false, true, true], [true, true, false, false, false, true],
      [true, true, false, false, true, false], [true, true, false, false, true, true],
      [true, true, false, true, false, false]].getD q.val []

private def tests : List (List Bool) := [[true], [], [false, true], [false, false, true],
      [false], [true, true]]

private def recover (tag : Nat) : Option (Fin 25) :=
  (([(3494, 0), (427, 1), (3558, 2), (492, 3), (2486, 4), (411, 5), (2422, 6), (3495, 7),
      (426, 8), (3557, 9), (748, 10), (1431, 11), (410, 12), (431, 13), (488, 14), (407, 15),
      (2426, 16), (3493, 17), (685, 18), (4069, 19), (744, 20), (423, 21), (3562, 22), (484, 23),
      (2494, 24)] : List (Nat × Fin 25)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 13 needs exactly 25 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 13 25 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift13
