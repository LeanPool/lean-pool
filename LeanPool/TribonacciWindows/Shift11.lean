/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 11

This generated certificate maps 25 windows of length 12 to 21 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift11
open Letter

private def windows (q : Fin 25) : List Letter :=
  ([[a, b, a, c, a, b, a, a, b, a, c, a],
    [b, a, c, a, b, a, a, b, a, c, a, b],
    [a, c, a, b, a, a, b, a, c, a, b, a],
    [c, a, b, a, a, b, a, c, a, b, a, b],
    [a, b, a, a, b, a, c, a, b, a, b, a],
    [b, a, a, b, a, c, a, b, a, b, a, c],
    [a, a, b, a, c, a, b, a, b, a, c, a],
    [a, b, a, c, a, b, a, b, a, c, a, b],
    [b, a, c, a, b, a, b, a, c, a, b, a],
    [a, c, a, b, a, b, a, c, a, b, a, a],
    [c, a, b, a, b, a, c, a, b, a, a, b],
    [a, b, a, b, a, c, a, b, a, a, b, a],
    [b, a, b, a, c, a, b, a, a, b, a, c],
    [c, a, b, a, a, b, a, c, a, b, a, c],
    [a, b, a, a, b, a, c, a, b, a, c, a],
    [b, a, a, b, a, c, a, b, a, c, a, b],
    [a, a, b, a, c, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, c, a, b, a, a],
    [b, a, c, a, b, a, c, a, b, a, a, b],
    [a, c, a, b, a, c, a, b, a, a, b, a],
    [c, a, b, a, c, a, b, a, a, b, a, c],
    [c, a, b, a, a, b, a, c, a, b, a, a],
    [a, b, a, a, b, a, c, a, b, a, a, b],
    [b, a, a, b, a, c, a, b, a, a, b, a],
    [a, a, b, a, c, a, b, a, a, b, a, c]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 25) : Option (Fin 25) × Option (Fin 25) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 0, some 1), (some 2, some 13),
      (some 14, some 15), (some 16, none), (some 17, some 18), (some 19, some 20),
      (some 6, none), (some 7, some 8), (some 9, some 10), (some 11, some 12), (some 0, some 1),
      (some 2, some 21), (some 22, some 23), (some 24, none), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12)].getD q.val (none, none)

private def row (q : Fin 21) : Option (Fin 21) × Option (Fin 21) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 3), (some 10, some 11), (some 0, some 1), (some 2, some 12),
      (some 4, some 13), (some 0, some 14), (some 15, some 16), (some 6, none), (some 9, some 3),
      (some 2, some 17), (some 18, some 19), (some 20, none), (some 6, none), (some 7, some 8),
      (some 9, some 3), (some 10, some 11)].getD q.val (none, none)

private def machine : Machine 21 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [a, b, a, b, a, c, a, b, a, a, a, c, c, b, b, a, c, a, b, a, c].getD q.val a

private def data : Windows 25 21 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 3, 10, 11, 12, 4, 13, 6, 0, 14, 15, 16, 17, 18, 19,
      20].getD q.val 0
  depth := 4

private theorem consistent : Consistent data 11 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 21) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, false, false],
      [true, false, true], [true, true, false], [true, false, false, false],
      [true, false, false, true], [true, false, true, false], [true, true, false, false],
      [true, true, false, true], [true, false, false, true, true],
      [true, false, true, false, true], [true, true, false, false, true],
      [true, true, false, true, false], [true, true, false, true, true],
      [true, true, false, false, true, true], [true, true, false, true, false, false],
      [true, true, false, true, false, true],
      [true, true, false, true, true, false]].getD q.val []

private def tests : List (List Bool) := [[true], [], [true, true], [false, true], [false]]

private def recover (tag : Nat) : Option (Fin 21) :=
  (([(422, 0), (458, 1), (359, 2), (456, 3), (693, 4), (398, 5), (439, 6), (426, 7), (455, 8),
      (358, 9), (406, 10), (335, 11), (460, 12), (394, 13), (457, 14), (613, 15), (972, 16),
      (452, 17), (697, 18), (390, 19),
      (447, 20)] : List (Nat × Fin 21)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 11 needs exactly 21 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 11 21 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift11
