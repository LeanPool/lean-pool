/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 14

This generated certificate maps 31 windows of length 15 to 23 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift14
open Letter

private def windows (q : Fin 31) : List Letter :=
  ([[a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, c],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a, b],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, a, b],
    [a, c, a, b, a, a, b, a, c, a, b, a, a, b, a],
    [c, a, b, a, a, b, a, c, a, b, a, a, b, a, c],
    [a, b, a, a, b, a, c, a, b, a, a, b, a, c, a],
    [b, a, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, a, b, a, c, a, b, a, a, b, a, c, a, b, a]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 31) : Option (Fin 31) × Option (Fin 31) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 14), (some 15, some 16),
      (some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some 23),
      (some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 24, some 25), (some 26, some 27),
      (some 28, some 29), (some 30, none), (some 0, some 1), (some 2, some 3), (some 4, some 5),
      (some 6, none), (some 7, some 8), (some 9, some 10),
      (some 11, some 12)].getD q.val (none, none)

private def row (q : Fin 23) : Option (Fin 23) × Option (Fin 23) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 3), (some 10, some 11), (some 12, some 1), (some 13, some 3),
      (some 14, some 15), (some 16, some 17), (some 18, some 3), (some 0, some 1),
      (some 4, some 5), (some 7, some 8), (some 9, some 3), (some 19, some 20),
      (some 21, some 22), (some 14, some 15), (some 0, some 1), (some 2, some 3),
      (some 4, some 5), (some 6, none)].getD q.val (none, none)

private def machine : Machine 23 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [b, a, c, a, b, a, a, b, a, c, b, a, c, b, a, b, c, a, b, a, b, a, c].getD q.val a

private def data : Windows 31 23 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 3, 10, 11, 12, 1, 13, 3, 14, 15, 6, 16, 17, 18, 3,
      19, 20, 21, 22, 14, 15, 6].getD q.val 0
  depth := 5

private theorem consistent : Consistent data 14 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 23) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, false, false],
      [true, false, true], [true, true, false], [true, false, false, false],
      [true, false, false, true], [true, false, true, false], [true, true, false, false],
      [true, true, false, true], [true, false, false, false, false],
      [true, false, false, true, false], [true, false, true, false, false],
      [true, false, true, false, true], [true, true, false, false, false],
      [true, true, false, false, true], [true, true, false, true, false],
      [true, true, false, false, false, false], [true, true, false, false, false, true],
      [true, true, false, false, true, false],
      [true, true, false, false, true, true]].getD q.val []

private def tests : List (List Bool) := [[true, false], [], [false], [false, false, false],
      [false, false], [true, true]]

private def recover (tag : Nat) : Option (Fin 23) :=
  (([(1707, 0), (693, 1), (1775, 2), (724, 3), (1962, 4), (437, 5), (1894, 6), (1723, 7),
      (677, 8), (1759, 9), (3513, 10), (421, 11), (1711, 12), (1771, 13), (1958, 14), (441, 15),
      (1695, 16), (661, 17), (1755, 18), (1703, 19), (697, 20), (1767, 21),
      (732, 22)] : List (Nat × Fin 23)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 14 needs exactly 23 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 14 23 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift14
